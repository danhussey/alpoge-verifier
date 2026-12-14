"""JSON bridge allowing stdlib-only Antigravity `run_workflow` scripts (any Python version)
to invoke `alpoge_verifier`'s exact Pydantic schemas, ClaimLedger, Lean4Oracle, and
HumanHandoverDossier compiler inside the project's `.venv`.
"""

from __future__ import annotations

import asyncio
import json
import sys
from pathlib import Path
from typing import Any

from .benchmark import (
    BenchmarkStore,
    default_lean4_calibration_ladder,
    seed_memory_bank_from_ladder,
)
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
from .plugins.formal_math import FormalMathPlugin, Lean4Oracle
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
    PriorArtDossier,
    SaturationSnapshot,
)
from .telemetry import BenchmarkAnalyzer, TrialRecord, classify_failure_regime


def _load_payload() -> dict[str, Any]:
    return json.loads(sys.stdin.read() or "{}")


def _emit(data: Any) -> None:
    print(json.dumps(data, default=str))


def _inline_json_schema(schema: dict[str, Any]) -> dict[str, Any]:
    """Recursively dereferences Pydantic `$defs`/`$ref` into a standalone JSON Schema."""
    defs = schema.get("$defs", {})

    def _resolve(node: Any) -> Any:
        if isinstance(node, list):
            return [_resolve(item) for item in node]
        if not isinstance(node, dict):
            return node
        if "$ref" in node:
            ref = node["$ref"]
            prefix = "#/$defs/"
            if ref.startswith(prefix) and ref[len(prefix) :] in defs:
                merged = dict(defs[ref[len(prefix) :]])
                for k, v in node.items():
                    if k != "$ref":
                        merged[k] = v
                return _resolve(merged)
        return {k: _resolve(v) for k, v in node.items() if k != "$defs"}

    return _resolve(schema)


async def _dispatch(cmd: str, payload: dict[str, Any]) -> Any:
    if cmd == "schemas":
        return {
            "ExplorerReport": _inline_json_schema(ExplorerReport.model_json_schema()),
            "FailureModeVerdict": _inline_json_schema(FailureModeVerdict.model_json_schema()),
            "BlankSlateResult": _inline_json_schema(BlankSlateResult.model_json_schema()),
            "failure_modes": [m.model_dump(mode="json") for m in FormalMathPlugin().failure_modes()],
        }

    if cmd == "explorer_prompt":
        ledger = ClaimLedger(Path(payload["ledger_root"]), payload["run_id"])
        controls = [ControlObject.model_validate(c) for c in payload["controls"]]
        prior_art = (
            PriorArtDossier.model_validate(payload["prior_art"])
            if payload.get("prior_art")
            else None
        )
        return {
            "system": explorer_system_instructions(),
            "prompt": build_explorer_prompt(
                goal=payload["goal"],
                locked_spec=payload["locked_spec"],
                seed_id=payload["seed_id"],
                seed_strategy=payload["seed_strategy"],
                controls=controls,
                certified_cards=ledger.get_certified_cards(),
                prior_art=prior_art,
                dead_ends=ledger.get_dead_end_signatures(),
                feedback_from_previous_cycle=payload.get("feedback", ""),
            ),
        }

    if cmd == "record_explorer":
        ledger = ClaimLedger(Path(payload["ledger_root"]), payload["run_id"])
        report = ExplorerReport.model_validate(payload["report"])
        ledger.record_explorer_report(report)
        return report.model_dump(mode="json")

    if cmd == "verify_lean":
        oracle = Lean4Oracle(
            timeout_s=float(payload.get("timeout_s", 45.0)),
            require_independent_checker=bool(payload.get("require_independent_checker", True)),
        )
        claim = ClaimSpec.model_validate(payload["claim"])
        controls = [ControlObject.model_validate(c) for c in payload["controls"]]
        report = await oracle.verify(
            claim=claim,
            workspace=Path(payload["workspace"]),
            locked_spec=payload["locked_spec"],
            controls=controls,
        )
        if payload.get("ledger_root") and payload.get("run_id"):
            ledger = ClaimLedger(Path(payload["ledger_root"]), payload["run_id"])
            ledger.record_oracle_report(claim.claim_id, report)
            if not report.passed:
                st = (
                    EpistemicStatus.KILLED_BY_CONTROL
                    if not report.controls_separated
                    else EpistemicStatus.ORACLE_FAILED
                )
                ledger.record_status_event(claim.claim_id, st, str(report.diagnostics))
        return report.model_dump(mode="json")

    if cmd == "reviewer_prompt":
        claim = ClaimSpec.model_validate(payload["claim"])
        oracle_report = payload["oracle_report"]
        from .schemas import OracleReport

        oracle_obj = OracleReport.model_validate(oracle_report)
        controls = [ControlObject.model_validate(c) for c in payload["controls"]]
        mode = FailureModeSpec.model_validate(payload["mode"])
        return {
            "system": blind_reviewer_system_instructions(mode),
            "prompt": build_blind_reviewer_prompt(
                claim=claim,
                locked_spec=payload["locked_spec"],
                artifact_contents=payload["artifact_contents"],
                oracle_report=oracle_obj,
                controls=controls,
                mode=mode,
                reviewer_pass=int(payload.get("reviewer_pass", 1)),
            ),
        }

    if cmd == "record_reviews":
        ledger = ClaimLedger(Path(payload["ledger_root"]), payload["run_id"])
        claim_id = payload["claim_id"]
        verdicts = [FailureModeVerdict.model_validate(v) for v in payload["verdicts"]]
        for v in verdicts:
            ledger.record_review_verdict(claim_id, v)
        mon = SaturationMonitor(max_passes=10, zero_novelty_streak_to_stop=1)
        snap = mon.record_pass(int(payload.get("pass_index", 1)), verdicts)
        fatal_or_major = [
            obj.model_dump(mode="json")
            for v in verdicts
            for obj in v.objections
            if obj.severity in ("fatal", "major")
        ]
        if fatal_or_major:
            ledger.record_status_event(
                claim_id,
                EpistemicStatus.REJECTED_BY_CRITIC,
                f"Blind panel raised {len(fatal_or_major)} fatal/major objections.",
            )
        return {
            "cleared_modes": sorted(v.mode_id for v in verdicts if v.decision == "CLEAR"),
            "fatal_or_major": fatal_or_major,
            "saturation_snapshot": snap.model_dump(mode="json"),
            "irreducible_uncertainties": mon.irreducible_uncertainties,
        }

    if cmd == "blank_slater_prompt":
        ledger = ClaimLedger(Path(payload["ledger_root"]), payload["run_id"])
        claim = ClaimSpec.model_validate(payload["claim"])
        controls = [ControlObject.model_validate(c) for c in payload["controls"]]
        return {
            "system": blank_slater_system_instructions(),
            "prompt": build_blank_slater_prompt(
                claim=claim,
                locked_spec=payload["locked_spec"],
                controls=controls,
                certified_cards=ledger.get_certified_cards(),
            ),
        }

    if cmd == "record_blank_slate_and_escalate":
        ledger = ClaimLedger(Path(payload["ledger_root"]), payload["run_id"])
        claim = ClaimSpec.model_validate(payload["claim"])
        bs_raw = BlankSlateResult.model_validate(payload["blank_slate"])
        from .schemas import OracleReport

        repro_oracle = OracleReport.model_validate(payload["repro_oracle"])
        bs_final = bs_raw.model_copy(
            update={
                "succeeded": bool(bs_raw.succeeded and repro_oracle.passed),
                "oracle_report": repro_oracle,
            }
        )
        ledger.record_blank_slate(bs_final)
        if not bs_final.succeeded:
            ledger.record_status_event(
                claim.claim_id,
                EpistemicStatus.BLANK_SLATE_FAILED,
                f"Blank-slate oracle failed: {repro_oracle.diagnostics}",
            )
            return {"certified": False, "blank_slate": bs_final.model_dump(mode="json")}

        primary_oracle = OracleReport.model_validate(payload["primary_oracle"])
        snap_dir = ledger.snapshot_artifacts(
            claim.claim_id, Path(payload["workspace"]), payload["lean_files"]
        )
        cleared_modes = sorted(payload["cleared_modes"])
        card = CertifiedClaimCard(
            claim_id=claim.claim_id,
            title=claim.title,
            origin=claim.origin,
            formal_statement=claim.formal_statement,
            informal_statement=claim.informal_statement,
            assumptions=claim.assumptions,
            oracle_name=primary_oracle.oracle_name,
            receipt_hash=primary_oracle.receipt_hash,
            cleared_failure_modes=cleared_modes,
            blank_slate_reproved=True,
            artifact_snapshot_dir=str(snap_dir),
            interface_summary=(
                f"{claim.informal_statement} Machine-verified by Lean 4.36.0 + leanchecker "
                f"(axioms={primary_oracle.axioms_used}, controls separated, {len(cleared_modes)}/5 "
                f"blind snipers cleared, blank-slate independently reproved)."
            ),
        )
        ledger.escalate_certified_claim(card)
        return {"certified": True, "card": card.model_dump(mode="json")}

    if cmd == "compile_handover":
        ledger = ClaimLedger(Path(payload["ledger_root"]), payload["run_id"])
        snaps = [SaturationSnapshot.model_validate(s) for s in payload.get("saturation_history", [])]
        dossier = compile_handover_dossier(
            run_id=payload["run_id"],
            goal=payload["goal"],
            certified_claims=ledger.get_certified_cards(),
            outcome_counts=ledger.get_outcome_counts(),
            dead_end_signatures=ledger.get_dead_end_signatures(),
            saturation_history=snaps,
            irreducible_uncertainties=payload.get("irreducible_uncertainties", []),
            token_usage_summary=payload.get("token_usage_summary", {}),
        )
        md_path = ledger.run_dir / "HANDOVER_DOSSIER.md"
        json_path = ledger.run_dir / "HANDOVER_DOSSIER.json"
        md_path.write_text(dossier.markdown_report, encoding="utf-8")
        json_path.write_text(dossier.model_dump_json(indent=2), encoding="utf-8")
        return {
            "md_path": str(md_path),
            "json_path": str(json_path),
            "markdown_report": dossier.markdown_report,
        }

    if cmd == "ladder_tasks":
        min_tier = int(payload.get("min_tier", 1))
        tasks = [t for t in default_lean4_calibration_ladder() if t.tier >= min_tier]
        return {
            "tasks": [
                {
                    "task_id": t.task_id,
                    "tier": t.tier,
                    "title": t.title,
                    "goal": t.goal,
                    "locked_spec": t.locked_spec,
                    "controls": [c.model_dump(mode="json") for c in t.controls],
                    "tags": t.tags,
                }
                for t in tasks
            ]
        }

    if cmd == "seed_memory_bank":
        bank = CertifiedMemoryBank(Path(payload["bank_db"]))
        admitted = await seed_memory_bank_from_ladder(
            bank,
            default_lean4_calibration_ladder(),
            work_dir=Path(payload["seed_work_dir"]),
            require_lean_verification=bool(payload.get("require_lean_verification", True)),
        )
        return {"admitted": admitted, "counts": bank.count()}

    if cmd == "retrieve_memory":
        bank = CertifiedMemoryBank(Path(payload["bank_db"]))
        dossier = bank.retrieve_prior_art(
            goal=payload["goal"],
            domain=payload.get("domain", "formal_math_cs"),
            tags=payload.get("tags", []),
            max_entries=int(payload.get("max_entries", 4)),
        )
        return dossier.model_dump(mode="json")

    if cmd == "record_trial":
        store = BenchmarkStore(Path(payload["bench_db"]))
        regime = classify_failure_regime(
            certified=bool(payload["certified"]),
            oracle_passed=payload.get("oracle_passed"),
            controls_separated=payload.get("controls_separated"),
            spec_integrity_ok=payload.get("spec_integrity_ok"),
            forbidden_constructs=payload.get("forbidden_constructs"),
            critic_fatal_count=int(payload.get("critic_fatal_count", 0)),
            blank_slate_passed=payload.get("blank_slate_passed"),
            stop_reasons=payload.get("stop_reasons"),
            explorer_statuses=payload.get("explorer_statuses"),
        )
        trial = TrialRecord(
            task_id=payload["task_id"],
            tier=int(payload["tier"]),
            repeat_idx=int(payload["repeat_idx"]),
            model_tier=payload["model_tier"],
            harness_name=payload["harness_name"],
            memory_mode=payload.get("memory_mode", "cold"),
            certified=bool(payload["certified"]),
            regime=regime,
            total_tokens=int(payload.get("total_tokens", 0)),
            worker_calls=int(payload.get("worker_calls", 0)),
            wall_seconds=float(payload.get("wall_seconds", 0.0)),
            oracle_receipt_hash=str(payload.get("oracle_receipt_hash", "")),
            notes=str(payload.get("notes", "")),
        )
        store.record(trial)
        return trial.model_dump(mode="json")

    if cmd == "compile_benchmark_report":
        store = BenchmarkStore(Path(payload["bench_db"]))
        trials = store.load_all()
        analyzer = BenchmarkAnalyzer(trials)
        comparisons = [tuple(pair) for pair in payload.get("comparisons", [])]
        md = analyzer.render_markdown_report(
            benchmark_name=payload["benchmark_name"],
            comparisons=comparisons,
        )
        out_dir = Path(payload["out_dir"]).resolve()
        out_dir.mkdir(parents=True, exist_ok=True)
        md_path = out_dir / "BENCHMARK_REPORT.md"
        json_path = out_dir / "BENCHMARK_REPORT.json"
        md_path.write_text(md, encoding="utf-8")
        json_payload = {
            "benchmark_name": payload["benchmark_name"],
            "summaries": [s.model_dump(mode="json") for s in analyzer.summarize()],
            "comparisons": [
                analyzer.compare_paired(b, c).model_dump(mode="json")
                for b, c in comparisons
            ],
            "trials": [t.model_dump(mode="json") for t in trials],
        }
        json_path.write_text(json.dumps(json_payload, indent=2) + "\n", encoding="utf-8")
        return {
            "md_path": str(md_path),
            "json_path": str(json_path),
            "markdown_report": md,
        }

    raise ValueError(f"Unknown bridge command: {cmd}")


def main() -> None:
    if len(sys.argv) < 2:
        raise SystemExit("Usage: python -m alpoge_verifier.workflow_bridge <command>")
    cmd = sys.argv[1]
    payload = _load_payload()
    result = asyncio.run(_dispatch(cmd, payload))
    _emit(result)


if __name__ == "__main__":
    main()
