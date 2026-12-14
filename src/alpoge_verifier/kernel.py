"""Deterministic Python Epistemic Kernel orchestrating ephemeral Antigravity workers.

Implements the full Alpöge verification pipeline:
  Stage 0: Literature Scout -> PriorArtDossier
  Stage 1: Seeded Parallel Explorers (distant seeds + shared controls + first_unjustified_step)
  Stage 2: Hard Gate 1 — Deterministic Non-LLM Oracle (target + control separation)
  Stage 3: Hard Gate 2 — Route Around Claimant (concurrent blind failure-mode snipers, NO CoT)
  Stage 4: Hard Gate 3 — Statement-Only Blank-Slate Independent Re-derivation -> Oracle
  Stage 5: Sideways Discovery Pipeline (same Gates 1–3 before any Executive pivot)
  Stage 6: Certified Escalation + Saturation Tracking -> HumanHandoverDossier
"""

from __future__ import annotations

import asyncio
import uuid
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .contracts import (
    blank_slater_system_instructions,
    blind_reviewer_system_instructions,
    build_blank_slater_prompt,
    build_blind_reviewer_prompt,
    build_explorer_prompt,
    explorer_system_instructions,
)
from .ledger import ClaimLedger
from .memory_bank import CertifiedMemoryBank
from .plugins.base import DomainPlugin, ExplorationSeed
from .runner import AgentBackend, WorkerBudget, WorkerRunRequest, WorkerRunResult
from .saturation import SaturationMonitor, compile_handover_dossier
from .schemas import (
    BlankSlateResult,
    CertifiedClaimCard,
    ClaimSpec,
    ControlObject,
    EpistemicStatus,
    ExplorerReport,
    FailureModeSpec,
    FailureModeVerdict,
    HumanHandoverDossier,
    OracleReport,
    PriorArtDossier,
)


@dataclass
class KernelConfig:
    """Tunable parameters for an epistemic verification run."""

    ledger_root: Path
    work_root: Path
    max_revision_cycles: int = 2
    max_review_passes: int = 3
    zero_novelty_streak_to_stop: int = 2
    require_blank_slate_repro: bool = True
    enable_sideways_pipeline: bool = True
    max_concurrent_workers: int | None = None
    explorer_budget: WorkerBudget = field(
        default_factory=lambda: WorkerBudget(
            max_model_calls=12,
            max_tool_calls=30,
            max_total_tokens=96_000,
            compaction_threshold=45_000,
        )
    )
    reviewer_budget: WorkerBudget = field(
        default_factory=lambda: WorkerBudget(
            max_model_calls=6,
            max_tool_calls=15,
            max_total_tokens=48_000,
            compaction_threshold=30_000,
        )
    )
    blank_slater_budget: WorkerBudget = field(
        default_factory=lambda: WorkerBudget(
            max_model_calls=12,
            max_tool_calls=30,
            max_total_tokens=96_000,
            compaction_threshold=45_000,
        )
    )


class EpistemicKernel:
    """Deterministic Python state machine governing untrusted LLM workers."""

    def __init__(
        self,
        plugin: DomainPlugin,
        backend: AgentBackend,
        config: KernelConfig,
        run_id: str | None = None,
        memory_bank: CertifiedMemoryBank | None = None,
    ) -> None:
        self.plugin = plugin
        self.backend = backend
        self.config = config
        self.run_id = run_id or f"run-{uuid.uuid4().hex[:10]}"
        self.ledger = ClaimLedger(config.ledger_root, self.run_id)
        self.memory_bank = memory_bank
        self.run_work_dir = (config.work_root / self.run_id).resolve()
        self.run_work_dir.mkdir(parents=True, exist_ok=True)
        self._worker_sem: asyncio.Semaphore | None = (
            asyncio.Semaphore(config.max_concurrent_workers)
            if config.max_concurrent_workers is not None
            else None
        )
        self._usage = {
            "prompt_tokens": 0,
            "candidate_tokens": 0,
            "thought_tokens": 0,
            "total_tokens": 0,
            "worker_calls": 0,
        }

    async def _invoke_worker(self, req: WorkerRunRequest) -> WorkerRunResult:
        if self._worker_sem is None:
            res = await self.backend.run_worker(req)
        else:
            async with self._worker_sem:
                res = await self._invoke_worker(req)
        return res

    def _track_usage(self, res: WorkerRunResult) -> None:
        self._usage["prompt_tokens"] += res.prompt_tokens
        self._usage["candidate_tokens"] += res.candidate_tokens
        self._usage["thought_tokens"] += res.thought_tokens
        self._usage["total_tokens"] += res.total_tokens
        self._usage["worker_calls"] += 1

    async def run(
        self,
        *,
        goal: str,
        locked_spec: str,
        controls: list[ControlObject] | None = None,
        seeds: list[ExplorationSeed] | None = None,
        retrieval_tags: list[str] | None = None,
    ) -> HumanHandoverDossier:
        """Executes the full Alpöge pipeline and emits a HumanHandoverDossier."""
        active_controls = (
            controls if controls is not None else self.plugin.default_controls(goal)
        )
        active_seeds = (
            seeds if seeds is not None else self.plugin.distant_seeds(goal)
        )

        # Stage 0: Grounded Literature / Library Scout + Certified Memory Bank retrieval
        prior_art = await self.plugin.scout_literature(goal, self.backend, self.run_work_dir)
        if self.memory_bank is not None:
            mem_dossier = self.memory_bank.retrieve_prior_art(
                goal=f"{goal}\n{locked_spec}",
                domain=self.plugin.name,
                tags=retrieval_tags,
            )
            prior_art = PriorArtDossier(
                goal=prior_art.goal,
                entries=prior_art.entries + mem_dossier.entries,
                canonical_definitions=prior_art.canonical_definitions
                + mem_dossier.canonical_definitions,
                known_barriers=prior_art.known_barriers + mem_dossier.known_barriers,
            )

        # Stage 1: Seeded Parallel Explorers on Deliberately Distant Seeds
        explorer_tasks = [
            self._run_explorer(
                goal=goal,
                locked_spec=locked_spec,
                seed=seed,
                controls=active_controls,
                prior_art=prior_art,
                cycle=0,
            )
            for seed in active_seeds
        ]
        explorer_results = await asyncio.gather(*explorer_tasks)

        saturation = SaturationMonitor(
            max_passes=self.config.max_review_passes,
            zero_novelty_streak_to_stop=self.config.zero_novelty_streak_to_stop,
        )

        # Queue of (ClaimSpec, workspace_dir, origin_seed, locked_spec_for_claim)
        candidates: list[tuple[ClaimSpec, Path, ExplorationSeed, str]] = []

        for seed, ws_dir, report in explorer_results:
            if report is None:
                continue
            self.ledger.record_explorer_report(report)

            # Primary surviving claim
            if report.status == "survived_exploration" and report.candidate_claim is not None:
                candidates.append((report.candidate_claim, ws_dir, seed, locked_spec))

            # Sideways Arrival Capture (Alpöge B.6 — E2 dual discovery!)
            if self.config.enable_sideways_pipeline:
                for sideways in report.sideways_discoveries:
                    sideways_claim = sideways.claim.model_copy(
                        update={"origin": "sideways_dual"}
                    )
                    # Sideways claims are verified against their OWN formal statement,
                    # still constrained by the shared Control Suite!
                    candidates.append(
                        (sideways_claim, ws_dir, seed, sideways_claim.formal_statement)
                    )

        # Stages 2–4: Verify each candidate through Oracle -> Blind Snipers -> Blank Slater
        for claim, ws_dir, seed, claim_spec_lock in candidates:
            await self._verify_and_escalate_candidate(
                goal=goal,
                claim=claim,
                workspace=ws_dir,
                seed=seed,
                locked_spec=claim_spec_lock,
                controls=active_controls,
                prior_art=prior_art,
                saturation=saturation,
            )

        dossier = compile_handover_dossier(
            run_id=self.run_id,
            goal=goal,
            certified_claims=self.ledger.get_certified_cards(),
            outcome_counts=self.ledger.get_outcome_counts(),
            dead_end_signatures=self.ledger.get_dead_end_signatures(),
            saturation_history=saturation.history,
            irreducible_uncertainties=saturation.irreducible_uncertainties,
            token_usage_summary=dict(self._usage),
        )

        dossier_md = self.ledger.run_dir / "HANDOVER_DOSSIER.md"
        dossier_json = self.ledger.run_dir / "HANDOVER_DOSSIER.json"
        dossier_md.write_text(dossier.markdown_report, encoding="utf-8")
        dossier_json.write_text(dossier.model_dump_json(indent=2), encoding="utf-8")
        return dossier

    async def _run_explorer(
        self,
        *,
        goal: str,
        locked_spec: str,
        seed: ExplorationSeed,
        controls: list[ControlObject],
        prior_art: PriorArtDossier | None,
        cycle: int,
        feedback: str = "",
    ) -> tuple[ExplorationSeed, Path, ExplorerReport | None]:
        ws_dir = self.run_work_dir / f"explorer_{seed.seed_id}_c{cycle}"
        ws_dir.mkdir(parents=True, exist_ok=True)

        prompt = build_explorer_prompt(
            goal=goal,
            locked_spec=locked_spec,
            seed_id=seed.seed_id,
            seed_strategy=seed.strategy,
            controls=controls,
            certified_cards=self.ledger.get_certified_cards(),
            prior_art=prior_art,
            dead_ends=self.ledger.get_dead_end_signatures(),
            feedback_from_previous_cycle=feedback,
        )
        req = WorkerRunRequest(
            role="explorer",
            system_instructions=explorer_system_instructions(),
            prompt=prompt,
            response_schema=ExplorerReport,
            workspace=ws_dir,
            read_only=False,
            allow_run_command=True,
            denied_path_substrings=self.plugin.sealed_path_substrings(),
            budget=self.config.explorer_budget,
            require_files_written=True,
            metadata={"seed_id": seed.seed_id, "cycle": cycle},
        )
        res = await self._invoke_worker(req)

        if res.parsed is None or not isinstance(res.parsed, ExplorerReport):
            self.ledger.record_status_event(
                seed.seed_id,
                EpistemicStatus.BUDGET_EXHAUSTED
                if "EXCEEDED" in res.stop_reason
                else EpistemicStatus.STALLED,
                f"Explorer returned no valid ExplorerReport (stop_reason={res.stop_reason}).",
            )
            return seed, ws_dir, None
        return seed, ws_dir, res.parsed

    async def _verify_and_escalate_candidate(
        self,
        *,
        goal: str,
        claim: ClaimSpec,
        workspace: Path,
        seed: ExplorationSeed,
        locked_spec: str,
        controls: list[ControlObject],
        prior_art: PriorArtDossier | None,
        saturation: SaturationMonitor,
    ) -> CertifiedClaimCard | None:
        current_claim = claim
        current_ws = workspace
        oracle_report: OracleReport | None = None

        # Revision loop (capped tightly; triggers fresh explorer workspace on retry)
        for cycle in range(self.config.max_revision_cycles + 1):
            # --- HARD GATE 1: Deterministic Non-LLM Oracle ---
            oracle_report = await self.plugin.run_oracle(
                claim=current_claim,
                workspace=current_ws,
                locked_spec=locked_spec,
                controls=controls,
            )
            self.ledger.record_oracle_report(current_claim.claim_id, oracle_report)

            if not oracle_report.passed:
                status = (
                    EpistemicStatus.KILLED_BY_CONTROL
                    if not oracle_report.controls_separated
                    else EpistemicStatus.ORACLE_FAILED
                )
                self.ledger.record_status_event(
                    current_claim.claim_id,
                    status,
                    f"Gate 1 Oracle failed: {oracle_report.diagnostics}",
                )
                # Over-certification on a negative control kills the line immediately.
                if not oracle_report.controls_separated:
                    return None
                if cycle >= self.config.max_revision_cycles:
                    return None

                # Retry in a FRESH workspace (no unbounded context growth!)
                feedback = (
                    f"Oracle failed (cycle {cycle}):\n"
                    f"Diagnostics: {oracle_report.diagnostics}\n"
                    f"Stderr: {oracle_report.stderr_excerpt}"
                )
                _, next_ws, revised = await self._run_explorer(
                    goal=goal,
                    locked_spec=locked_spec,
                    seed=seed,
                    controls=controls,
                    prior_art=prior_art,
                    cycle=cycle + 1,
                    feedback=feedback,
                )
                if (
                    revised is None
                    or revised.status != "survived_exploration"
                    or revised.candidate_claim is None
                ):
                    return None
                self.ledger.record_explorer_report(revised)
                current_claim = revised.candidate_claim.model_copy(
                    update={"origin": claim.origin}
                )
                current_ws = next_ws
                continue

            # --- HARD GATE 2: Route Around Claimant (Blind Failure-Mode Sniper Panel) ---
            artifact_contents = self._read_artifacts(current_ws, current_claim.artifact_files)
            panel_cleared, cleared_modes, fatal_objections = await self._run_blind_review_passes(
                claim=current_claim,
                workspace=current_ws,
                locked_spec=locked_spec,
                artifact_contents=artifact_contents,
                oracle_report=oracle_report,
                controls=controls,
                saturation=saturation,
            )

            if panel_cleared:
                break

            self.ledger.record_status_event(
                current_claim.claim_id,
                EpistemicStatus.REJECTED_BY_CRITIC,
                f"Blind panel raised {len(fatal_objections)} fatal/major objections.",
            )
            if cycle >= self.config.max_revision_cycles:
                return None

            objection_digest = "\n".join(
                f"- [{o.mode_id}/{o.severity}] {o.location}: {o.summary} "
                f"(Test: {o.falsification_test})"
                for o in fatal_objections
            )
            _, next_ws, revised = await self._run_explorer(
                goal=goal,
                locked_spec=locked_spec,
                seed=seed,
                controls=controls,
                prior_art=prior_art,
                cycle=cycle + 1,
                feedback=f"Blind failure-mode reviewers rejected claim:\n{objection_digest}",
            )
            if (
                revised is None
                or revised.status != "survived_exploration"
                or revised.candidate_claim is None
            ):
                return None
            self.ledger.record_explorer_report(revised)
            current_claim = revised.candidate_claim.model_copy(
                update={"origin": claim.origin}
            )
            current_ws = next_ws
        else:
            return None

        assert oracle_report is not None

        # --- HARD GATE 3: Statement-Only Blank-Slate Independent Re-derivation ---
        blank_slate_ok = True
        if self.config.require_blank_slate_repro:
            bs_result = await self._run_blank_slater(
                claim=current_claim,
                locked_spec=locked_spec,
                controls=controls,
            )
            self.ledger.record_blank_slate(bs_result)
            blank_slate_ok = bs_result.succeeded
            if not blank_slate_ok:
                self.ledger.record_status_event(
                    current_claim.claim_id,
                    EpistemicStatus.BLANK_SLATE_FAILED,
                    f"Statement-only re-derivation failed: {bs_result.divergences_from_spec}",
                )
                return None

        # --- ESCALATION TO CERTIFIED LEDGER ---
        snapshot_dir = self.ledger.snapshot_artifacts(
            current_claim.claim_id, current_ws, current_claim.artifact_files
        )
        card = CertifiedClaimCard(
            claim_id=current_claim.claim_id,
            title=current_claim.title,
            origin=current_claim.origin,
            formal_statement=current_claim.formal_statement,
            informal_statement=current_claim.informal_statement,
            assumptions=current_claim.assumptions,
            oracle_name=oracle_report.oracle_name,
            receipt_hash=oracle_report.receipt_hash,
            cleared_failure_modes=cleared_modes,
            blank_slate_reproved=blank_slate_ok,
            artifact_snapshot_dir=str(snapshot_dir),
            interface_summary=(
                f"{current_claim.informal_statement} Verified by {oracle_report.oracle_name} "
                f"(controls separated, {len(cleared_modes)} blind failure modes cleared, "
                f"blank-slate reproved={blank_slate_ok})."
            ),
        )
        self.ledger.escalate_certified_claim(card)
        if self.memory_bank is not None:
            snippet = "\n\n".join(
                (current_ws / f).read_text(encoding="utf-8", errors="replace")
                for f in current_claim.artifact_files
                if (current_ws / f).is_file()
            )
            try:
                self.memory_bank.admit_certified_card(
                    card,
                    domain=self.plugin.name,
                    source_run_id=self.run_id,
                    tags=[card.origin, card.oracle_name],
                    reusable_snippet=snippet,
                    require_blank_slate=self.config.require_blank_slate_repro,
                )
            except ValueError:
                pass
        return card

    async def _run_blind_review_passes(
        self,
        *,
        claim: ClaimSpec,
        workspace: Path,
        locked_spec: str,
        artifact_contents: dict[str, str],
        oracle_report: OracleReport,
        controls: list[ControlObject],
        saturation: SaturationMonitor,
    ) -> tuple[bool, list[str], list[Any]]:
        failure_modes: list[FailureModeSpec] = self.plugin.failure_modes()
        cleared_modes: set[str] = set()
        actionable_objections: list[Any] = []

        for pass_idx in range(1, self.config.max_review_passes + 1):
            # All failure-mode reviewers run CONCURRENTLY and BLIND to each other
            tasks = [
                self._run_single_blind_reviewer(
                    claim=claim,
                    workspace=workspace,
                    locked_spec=locked_spec,
                    artifact_contents=artifact_contents,
                    oracle_report=oracle_report,
                    controls=controls,
                    mode=mode,
                    pass_index=pass_idx,
                )
                for mode in failure_modes
            ]
            verdicts = await asyncio.gather(*tasks)

            pass_actionable = []
            for mode, verdict in zip(failure_modes, verdicts, strict=True):
                self.ledger.record_review_verdict(claim.claim_id, verdict)
                if verdict.decision == "CLEAR":
                    cleared_modes.add(mode.mode_id)
                for obj in verdict.objections:
                    if obj.severity in ("fatal", "major"):
                        pass_actionable.append(obj)

            snap = saturation.record_pass(pass_idx, verdicts)

            if pass_actionable:
                actionable_objections.extend(pass_actionable)
                return False, sorted(cleared_modes), actionable_objections

            if snap.saturated:
                break

        return True, sorted(cleared_modes), []

    async def _run_single_blind_reviewer(
        self,
        *,
        claim: ClaimSpec,
        workspace: Path,
        locked_spec: str,
        artifact_contents: dict[str, str],
        oracle_report: OracleReport,
        controls: list[ControlObject],
        mode: FailureModeSpec,
        pass_index: int,
    ) -> FailureModeVerdict:
        prompt = build_blind_reviewer_prompt(
            claim=claim,
            locked_spec=locked_spec,
            artifact_contents=artifact_contents,
            oracle_report=oracle_report,
            controls=controls,
            mode=mode,
            reviewer_pass=pass_index,
        )
        req = WorkerRunRequest(
            role="blind_reviewer",
            system_instructions=blind_reviewer_system_instructions(mode),
            prompt=prompt,
            response_schema=FailureModeVerdict,
            workspace=workspace,
            read_only=True,
            allow_run_command=False,
            budget=self.config.reviewer_budget,
            metadata={
                "claim_id": claim.claim_id,
                "mode_id": mode.mode_id,
                "pass_index": pass_index,
            },
        )
        res = await self._invoke_worker(req)

        if res.parsed is None or not isinstance(res.parsed, FailureModeVerdict):
            return FailureModeVerdict(
                mode_id=mode.mode_id,
                reviewer_pass=pass_index,
                decision="UNCERTAIN_NEEDS_HUMAN",
                residual_uncertainty=(
                    f"Blind reviewer for {mode.mode_id} failed to emit structured verdict "
                    f"(stop_reason={res.stop_reason})."
                ),
            )
        return res.parsed

    async def _run_blank_slater(
        self,
        *,
        claim: ClaimSpec,
        locked_spec: str,
        controls: list[ControlObject],
    ) -> BlankSlateResult:
        # Completely empty fresh directory — ZERO access to claimant workspace!
        bs_ws = self.run_work_dir / f"blank_slate_{claim.claim_id}"
        bs_ws.mkdir(parents=True, exist_ok=True)

        prompt = build_blank_slater_prompt(
            claim=claim,
            locked_spec=locked_spec,
            controls=controls,
            certified_cards=self.ledger.get_certified_cards(),
        )
        req = WorkerRunRequest(
            role="blank_slater",
            system_instructions=blank_slater_system_instructions(),
            prompt=prompt,
            response_schema=BlankSlateResult,
            workspace=bs_ws,
            read_only=False,
            allow_run_command=True,
            denied_path_substrings=self.plugin.sealed_path_substrings(),
            budget=self.config.blank_slater_budget,
            metadata={"claim_id": claim.claim_id},
        )
        res = await self._invoke_worker(req)

        if res.parsed is None or not isinstance(res.parsed, BlankSlateResult):
            return BlankSlateResult(
                claim_id=claim.claim_id,
                succeeded=False,
                divergences_from_spec=["Blank slater returned no structured result."],
                stop_reason=res.stop_reason,
            )

        bs_report = res.parsed
        if not bs_report.succeeded:
            return bs_report.model_copy(update={"stop_reason": res.stop_reason})

        # Never take the Blank Slater's word for it — run the deterministic Oracle!
        repro_files = [
            str(p.relative_to(bs_ws))
            for p in sorted(bs_ws.rglob("*"))
            if p.is_file()
        ]
        repro_claim = claim.model_copy(update={"artifact_files": repro_files})
        oracle = await self.plugin.run_oracle(
            claim=repro_claim,
            workspace=bs_ws,
            locked_spec=locked_spec,
            controls=controls,
        )
        return bs_report.model_copy(
            update={
                "succeeded": oracle.passed,
                "oracle_report": oracle,
                "stop_reason": res.stop_reason,
                "divergences_from_spec": (
                    bs_report.divergences_from_spec
                    if oracle.passed
                    else bs_report.divergences_from_spec + oracle.diagnostics
                ),
            }
        )

    @staticmethod
    def _read_artifacts(workspace: Path, artifact_files: list[str]) -> dict[str, str]:
        contents: dict[str, str] = {}
        root = workspace.resolve()
        for rel in artifact_files:
            p = (root / rel).resolve()
            if p.is_file() and (root in p.parents or p == root):
                contents[rel] = p.read_text(encoding="utf-8", errors="replace")
        return contents
