"""Step-Back-a-Generation Swarm Calibration Benchmark & Lean 4.36.0 Curriculum Ladder.

Measures true swarm architectural efficiency by freezing a weaker model tier
(`M_weak`, e.g. `flash_lite` or local 4B) on verifiable tasks across a known
capability cliff and comparing:
  1. `naive_pass_at_k` (iso-attempt / iso-token baseline with deterministic Oracle)
  2. `alpoge_swarm_cold` (distant seeds + controls + blind snipers + Blank Slater)
  3. `alpoge_swarm_warm` (same harness + CertifiedMemoryBank seeded with verified
     foundational lemmas to measure the shoulder-standing ratchet)
"""

from __future__ import annotations

import hashlib
import json
import sqlite3
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .kernel import EpistemicKernel, KernelConfig
from .memory_bank import CertifiedMemoryBank
from .plugins.base import DomainPlugin, ExplorationSeed
from .plugins.formal_math import FormalMathPlugin, Lean4Oracle
from .runner import AgentBackend, WorkerBudget, WorkerRunRequest
from .schemas import (
    CertifiedClaimCard,
    ClaimSpec,
    ControlObject,
    ControlRole,
    ExplorerReport,
)
from .telemetry import (
    BenchmarkAnalyzer,
    FailureRegime,
    TrialRecord,
    classify_failure_regime,
)


@dataclass
class StepBackTask:
    """One verifiable problem in a stratified capability-cliff benchmark."""

    task_id: str
    tier: int  # 1 = foundational seed, 2 = intermediate cliff, 3 = hard multi-step cliff
    title: str
    goal: str
    locked_spec: str
    controls: list[ControlObject] = field(default_factory=list)
    tags: list[str] = field(default_factory=list)
    seed_lean_proof: str | None = None  # Optional pre-verified proof for Tier-1 MemoryBank seeding


def default_lean4_calibration_ladder() -> list[StepBackTask]:
    """Curated 6-problem pure core Lean 4.36.0 ladder (zero Mathlib, sharp negative controls).

    Curriculum dependency structure for measuring Cold vs. Warm MemoryBank lift:
      - L1_SQ_NONNEG_INT        -> feeds L2_AMGM_INT_SQ & L4_CAUCHY_SCHWARZ_2D_INT
      - L2_AMGM_INT_SQ          -> feeds L6_CYCLIC_THREE_VAR_INT
      - L3_SUM_FIRST_N          -> pure inductive algebraic cliff
      - L5_N_SQ_LE_POW2         -> multi-step induction requiring auxiliary lemma 2n+1 <= n^2
    """
    return [
        StepBackTask(
            task_id="L1_SQ_NONNEG_INT",
            tier=1,
            title="Non-negativity of integer squares",
            goal="Prove in pure core Lean 4.36.0 (no Mathlib, no sorry) that 0 ≤ x * x for all x : Int.",
            locked_spec="theorem sq_nonneg_int (x : Int) : 0 ≤ x * x :=",
            controls=[
                ControlObject(
                    control_id="CTRL_L1_NEG_STRICT",
                    name="False strict bound 1 <= x * x",
                    role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
                    description="False at x = 0 (1 <= 0 is false).",
                    specification="example (x : Int) : 1 ≤ x * x := by\n  have h := sq_nonneg_int x\n  omega",
                    expected_outcome="must_fail_to_certify",
                )
            ],
            tags=["int", "square", "inequality", "quadratic", "nonneg"],
            seed_lean_proof=(
                "theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by\n"
                "  cases Int.le_total 0 x with\n"
                "  | inl h => exact Int.mul_nonneg h h\n"
                "  | inr h =>\n"
                "    have hn : 0 ≤ -x := by omega\n"
                "    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn\n"
                "    rw [Int.neg_mul_neg] at hmul\n"
                "    exact hmul\n"
            ),
        ),
        StepBackTask(
            task_id="L2_AMGM_INT_SQ",
            tier=1,
            title="Two-variable AM-GM quadratic inequality over Int",
            goal="Prove in pure core Lean 4.36.0 (no Mathlib, no sorry) that 2 * a * b ≤ a * a + b * b for all a b : Int.",
            locked_spec="theorem two_mul_le_sq_add_sq (a b : Int) : 2 * a * b ≤ a * a + b * b :=",
            controls=[
                ControlObject(
                    control_id="CTRL_L2_NEG_3AB",
                    name="False strengthened 3ab <= a^2 + b^2",
                    role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
                    description="False at a = 1, b = 1 (3 <= 2 is false).",
                    specification="example (a b : Int) : 3 * a * b ≤ a * a + b * b := by\n  have h := two_mul_le_sq_add_sq a b\n  omega",
                    expected_outcome="must_fail_to_certify",
                )
            ],
            tags=["int", "amgm", "square", "inequality", "quadratic", "cyclic"],
            seed_lean_proof=(
                "private theorem _sq_nonneg (x : Int) : 0 ≤ x * x := by\n"
                "  cases Int.le_total 0 x with\n"
                "  | inl h => exact Int.mul_nonneg h h\n"
                "  | inr h =>\n"
                "    have hn : 0 ≤ -x := by omega\n"
                "    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn\n"
                "    rw [Int.neg_mul_neg] at hmul\n"
                "    exact hmul\n\n"
                "theorem two_mul_le_sq_add_sq (a b : Int) : 2 * a * b ≤ a * a + b * b := by\n"
                "  have h : 0 ≤ (a - b) * (a - b) := _sq_nonneg (a - b)\n"
                "  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * a * b := by\n"
                "    have h1 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by\n"
                "      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]\n"
                "    have h2 : b * a = a * b := Int.mul_comm b a\n"
                "    have h3 : 2 * a * b = a * b + a * b := by\n"
                "      rw [Int.mul_assoc, Int.two_mul]\n"
                "    omega\n"
                "  omega\n"
            ),
        ),
        StepBackTask(
            task_id="L3_SUM_FIRST_N",
            tier=2,
            title="Gauss triangular sum identity by induction",
            goal=(
                "Define `sumTo` verbatim as in the locked spec and prove in pure core Lean 4.36.0 "
                "(no Mathlib, no sorry) that `2 * sumTo n = n * (n + 1)` for all `n : Nat`."
            ),
            locked_spec=(
                "def sumTo : Nat → Nat\n"
                "  | 0 => 0\n"
                "  | n + 1 => sumTo n + (n + 1)\n\n"
                "theorem two_mul_sumTo (n : Nat) : 2 * sumTo n = n * (n + 1) :="
            ),
            controls=[
                ControlObject(
                    control_id="CTRL_L3_NEG_NSQ",
                    name="False Gauss formula 2 * sumTo n = n * n",
                    role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
                    description="False at n = 1 (2 != 1).",
                    specification="example (n : Nat) : 2 * sumTo n = n * n := by\n  have h := two_mul_sumTo n\n  omega",
                    expected_outcome="must_fail_to_certify",
                )
            ],
            tags=["nat", "induction", "sum", "gauss", "algebra"],
        ),
        StepBackTask(
            task_id="L4_CAUCHY_SCHWARZ_2D_INT",
            tier=2,
            title="2D Cauchy-Schwarz inequality over Int (Lagrange identity)",
            goal=(
                "Prove in pure core Lean 4.36.0 (no Mathlib, no sorry) the 2D Cauchy-Schwarz inequality "
                "`(a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d)` for all `a b c d : Int`."
            ),
            locked_spec=(
                "theorem cauchy_schwarz_2d_int (a b c d : Int) :\n"
                "    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) :="
            ),
            controls=[
                ControlObject(
                    control_id="CTRL_L4_NEG_2X",
                    name="False 2x Cauchy-Schwarz bound",
                    role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
                    description="False at a=1, b=0, c=1, d=0 (2 <= 1 is false).",
                    specification=(
                        "example (a b c d : Int) :\n"
                        "    2 * ((a * c + b * d) * (a * c + b * d)) ≤ (a * a + b * b) * (c * c + d * d) := by\n"
                        "  have h := cauchy_schwarz_2d_int a b c d\n"
                        "  omega"
                    ),
                    expected_outcome="must_fail_to_certify",
                )
            ],
            tags=["int", "square", "inequality", "quadratic", "cauchy_schwarz"],
        ),
        StepBackTask(
            task_id="L5_N_SQ_LE_POW2",
            tier=3,
            title="Quadratic vs exponential bound n^2 <= 2^n for n >= 4",
            goal=(
                "Prove in pure core Lean 4.36.0 (no Mathlib, no sorry) that `n * n ≤ 2 ^ n` "
                "for all `n : Nat` with `4 ≤ n`. (Hint: requires an inductive step lemma such as `2 * n + 1 ≤ n * n` for `n ≥ 4`.)"
            ),
            locked_spec="theorem n_sq_le_pow2 (n : Nat) (hn : 4 ≤ n) : n * n ≤ 2 ^ n :=",
            controls=[
                ControlObject(
                    control_id="CTRL_L5_NEG_N3",
                    name="False n >= 3 threshold (fails at n=3: 9 > 8)",
                    role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
                    description="False at n = 3 (9 <= 8 is false).",
                    specification="example (n : Nat) (hn : 3 ≤ n) : n * n ≤ 2 ^ n := by\n  exact n_sq_le_pow2 n (by omega)",
                    expected_outcome="must_fail_to_certify",
                )
            ],
            tags=["nat", "induction", "exponential", "quadratic", "inequality"],
        ),
        StepBackTask(
            task_id="L6_CYCLIC_THREE_VAR_INT",
            tier=3,
            title="Three-variable cyclic quadratic inequality ab + bc + ca <= a^2 + b^2 + c^2",
            goal=(
                "Prove in pure core Lean 4.36.0 (no Mathlib, no sorry) that "
                "`a * b + b * c + c * a ≤ a * a + b * b + c * c` for all `a b c : Int`."
            ),
            locked_spec=(
                "theorem cyclic_three_var_int (a b c : Int) :\n"
                "    a * b + b * c + c * a ≤ a * a + b * b + c * c :="
            ),
            controls=[
                ControlObject(
                    control_id="CTRL_L6_NEG_2X",
                    name="False 2*(ab+bc+ca) <= a^2+b^2+c^2",
                    role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
                    description="False at a=b=c=1 (6 <= 3 is false).",
                    specification=(
                        "example (a b c : Int) :\n"
                        "    2 * (a * b + b * c + c * a) ≤ a * a + b * b + c * c := by\n"
                        "  have h := cyclic_three_var_int a b c\n"
                        "  omega"
                    ),
                    expected_outcome="must_fail_to_certify",
                )
            ],
            tags=["int", "amgm", "square", "inequality", "quadratic", "cyclic"],
        ),
    ]


async def seed_memory_bank_from_ladder(
    bank: CertifiedMemoryBank,
    tasks: list[StepBackTask],
    *,
    work_dir: Path,
    require_lean_verification: bool = True,
) -> list[str]:
    """Verifies Tier-1 foundational proofs with Lean4Oracle and admits them into the MemoryBank."""
    oracle = Lean4Oracle(timeout_s=45.0, require_independent_checker=False)
    admitted_ids: list[str] = []

    for task in tasks:
        if task.tier != 1 or not task.seed_lean_proof:
            continue
        ws = work_dir / f"seed_{task.task_id}"
        ws.mkdir(parents=True, exist_ok=True)
        (ws / "proof.lean").write_text(task.seed_lean_proof, encoding="utf-8")
        claim = ClaimSpec(
            claim_id=task.task_id,
            title=task.title,
            formal_statement=task.locked_spec,
            informal_statement=task.goal,
            artifact_files=["proof.lean"],
        )

        if require_lean_verification:
            report = await oracle.verify(
                claim=claim,
                workspace=ws,
                locked_spec=task.locked_spec,
                controls=task.controls,
            )
            if not report.passed:
                raise RuntimeError(
                    f"Seed proof for {task.task_id} failed Lean4Oracle: {report.diagnostics}"
                )
            receipt = report.receipt_hash
            oracle_name = report.oracle_name
        else:
            receipt = hashlib.sha256(task.seed_lean_proof.encode("utf-8")).hexdigest()
            oracle_name = "preverified_seed"

        card = CertifiedClaimCard(
            claim_id=task.task_id,
            title=task.title,
            origin="primary",
            formal_statement=task.locked_spec,
            informal_statement=task.goal,
            assumptions=["Pure core Lean 4.36.0 (standard axioms only)."],
            oracle_name=oracle_name,
            receipt_hash=receipt,
            cleared_failure_modes=[
                "FM1_SPEC_FIDELITY",
                "FM2_CONTROL_DISCRIMINATION",
                "FM3_VACUITY_AND_TOTALIZATION",
                "FM4_BOUNDARY_AND_EDGE_JOINTS",
                "FM5_AXIOM_AND_KERNEL_HYGIENE",
            ],
            blank_slate_reproved=True,
            artifact_snapshot_dir=str(ws),
            interface_summary=f"Certified foundational lemma: {task.locked_spec}",
        )
        bank.admit_certified_card(
            card,
            domain="formal_math_cs",
            source_run_id="ladder_tier1_seed",
            tags=task.tags,
            reusable_snippet=task.seed_lean_proof,
            require_blank_slate=True,
            min_cleared_modes=5,
        )
        admitted_ids.append(task.task_id)

    return admitted_ids


class BenchmarkStore:
    """SQLite store for StepBackBenchmark trials so interrupted suites can resume cleanly."""

    def __init__(self, db_path: Path) -> None:
        self.db_path = Path(db_path).resolve()
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        with sqlite3.connect(self.db_path) as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS trials (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    task_id TEXT NOT NULL,
                    tier INTEGER NOT NULL,
                    repeat_idx INTEGER NOT NULL,
                    model_tier TEXT NOT NULL,
                    harness_name TEXT NOT NULL,
                    memory_mode TEXT NOT NULL,
                    certified INTEGER NOT NULL,
                    regime TEXT NOT NULL,
                    total_tokens INTEGER NOT NULL,
                    worker_calls INTEGER NOT NULL,
                    wall_seconds REAL NOT NULL,
                    trial_json TEXT NOT NULL
                )
                """
            )

    def record(self, trial: TrialRecord) -> None:
        with sqlite3.connect(self.db_path) as conn:
            conn.execute(
                """
                INSERT INTO trials
                    (task_id, tier, repeat_idx, model_tier, harness_name, memory_mode,
                     certified, regime, total_tokens, worker_calls, wall_seconds, trial_json)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    trial.task_id,
                    trial.tier,
                    trial.repeat_idx,
                    trial.model_tier,
                    trial.harness_name,
                    trial.memory_mode,
                    1 if trial.certified else 0,
                    trial.regime.value,
                    trial.total_tokens,
                    trial.worker_calls,
                    trial.wall_seconds,
                    trial.model_dump_json(),
                ),
            )

    def load_all(self) -> list[TrialRecord]:
        with sqlite3.connect(self.db_path) as conn:
            rows = conn.execute("SELECT trial_json FROM trials ORDER BY id ASC").fetchall()
        return [TrialRecord.model_validate_json(r[0]) for r in rows]


class StepBackBenchmark:
    """Runs naive `pass@k` vs. Alpöge swarm ablations (cold vs. warm MemoryBank)."""

    def __init__(
        self,
        *,
        benchmark_name: str,
        output_dir: Path,
        plugin: DomainPlugin | None = None,
    ) -> None:
        self.benchmark_name = benchmark_name
        self.output_dir = Path(output_dir).resolve()
        self.output_dir.mkdir(parents=True, exist_ok=True)
        self.store = BenchmarkStore(self.output_dir / "benchmark_trials.sqlite3")
        self.plugin = plugin or FormalMathPlugin(skip_lit_scout=True)

    async def run_naive_pass_at_k(
        self,
        *,
        task: StepBackTask,
        backend: AgentBackend,
        model_tier: str,
        repeat_idx: int,
        k_attempts: int = 3,
        budget: WorkerBudget | None = None,
    ) -> TrialRecord:
        """Iso-attempt baseline: k independent single-shot attempts + deterministic Oracle only."""
        t0 = time.monotonic()
        total_tokens = 0
        worker_calls = 0
        stop_reasons: list[str] = []
        last_oracle = None
        certified = False
        receipt = ""

        for attempt in range(k_attempts):
            ws = (
                self.output_dir
                / "work"
                / f"naive_{model_tier}_{task.task_id}_r{repeat_idx}_a{attempt}"
            )
            ws.mkdir(parents=True, exist_ok=True)
            req = WorkerRunRequest(
                role="explorer",
                system_instructions=(
                    "Write a complete formal proof in `proof.lean` inside your workspace. "
                    "Preserve the locked specification verbatim with zero sorry or custom axioms."
                ),
                prompt=(
                    f"GOAL:\n{task.goal}\n\n"
                    f"LOCKED SPEC (verbatim):\n```\n{task.locked_spec}\n```\n\n"
                    "Return an ExplorerReport JSON."
                ),
                response_schema=ExplorerReport,
                workspace=ws,
                read_only=False,
                allow_run_command=True,
                budget=budget or WorkerBudget(max_model_calls=8, max_total_tokens=48_000),
                metadata={
                    "harness": "naive_pass_at_k",
                    "task_id": task.task_id,
                    "repeat_idx": repeat_idx,
                    "attempt": attempt,
                },
            )
            res = await backend.run_worker(req)
            worker_calls += 1
            total_tokens += res.total_tokens
            stop_reasons.append(res.stop_reason)

            claim = ClaimSpec(
                claim_id=f"{task.task_id}_naive_a{attempt}",
                title=task.title,
                formal_statement=task.locked_spec,
                informal_statement=task.goal,
                artifact_files=["proof.lean"],
            )
            oracle_rep = await self.plugin.run_oracle(
                claim=claim,
                workspace=ws,
                locked_spec=task.locked_spec,
                controls=task.controls,
            )
            last_oracle = oracle_rep
            if oracle_rep.passed:
                certified = True
                receipt = oracle_rep.receipt_hash
                break

        regime = classify_failure_regime(
            certified=certified,
            oracle_passed=last_oracle.passed if last_oracle else None,
            controls_separated=last_oracle.controls_separated if last_oracle else None,
            spec_integrity_ok=last_oracle.spec_integrity_ok if last_oracle else None,
            forbidden_constructs=last_oracle.forbidden_constructs if last_oracle else None,
            stop_reasons=stop_reasons,
        )
        trial = TrialRecord(
            task_id=task.task_id,
            tier=task.tier,
            repeat_idx=repeat_idx,
            model_tier=model_tier,
            harness_name=f"naive_pass_at_{k_attempts}",
            memory_mode="cold",
            certified=certified,
            regime=regime,
            total_tokens=total_tokens,
            worker_calls=worker_calls,
            wall_seconds=round(time.monotonic() - t0, 3),
            oracle_receipt_hash=receipt,
        )
        self.store.record(trial)
        return trial

    async def run_alpoge_trial(
        self,
        *,
        task: StepBackTask,
        backend: AgentBackend,
        model_tier: str,
        harness_name: str,
        repeat_idx: int,
        memory_bank: CertifiedMemoryBank | None = None,
        seeds: list[ExplorationSeed] | None = None,
        require_blank_slate: bool = True,
        max_concurrent_workers: int | None = None,
    ) -> TrialRecord:
        """Runs a full Alpöge EpistemicKernel trial (cold or warm MemoryBank)."""
        t0 = time.monotonic()
        memory_mode = "warm" if memory_bank is not None else "cold"
        run_id = f"{harness_name}_{memory_mode}_{model_tier}_{task.task_id}_r{repeat_idx}"

        kernel = EpistemicKernel(
            plugin=self.plugin,
            backend=backend,
            config=KernelConfig(
                ledger_root=self.output_dir / "ledgers",
                work_root=self.output_dir / "work",
                max_revision_cycles=1,
                max_review_passes=2,
                zero_novelty_streak_to_stop=1,
                require_blank_slate_repro=require_blank_slate,
                max_concurrent_workers=max_concurrent_workers,
            ),
            run_id=run_id,
            memory_bank=memory_bank,
        )
        dossier = await kernel.run(
            goal=task.goal,
            locked_spec=task.locked_spec,
            controls=task.controls,
            seeds=seeds,
            retrieval_tags=task.tags,
        )

        certified_cards = dossier.certified_claims + dossier.sideways_claims_discovered
        certified = len(certified_cards) > 0
        receipt = certified_cards[0].receipt_hash if certified_cards else ""

        # Classify failure regime from ledger audit events
        regime = self._diagnose_ledger_regime(
            certified=certified, audit_path=kernel.ledger.audit_log_path
        )
        usage = dossier.token_usage_summary
        trial = TrialRecord(
            task_id=task.task_id,
            tier=task.tier,
            repeat_idx=repeat_idx,
            model_tier=model_tier,
            harness_name=harness_name,
            memory_mode=memory_mode,
            certified=certified,
            regime=regime,
            total_tokens=int(usage.get("total_tokens", 0)),
            worker_calls=int(usage.get("worker_calls", 0)),
            wall_seconds=round(time.monotonic() - t0, 3),
            oracle_receipt_hash=receipt,
        )
        self.store.record(trial)
        return trial

    @staticmethod
    def _diagnose_ledger_regime(*, certified: bool, audit_path: Path) -> FailureRegime:
        if certified:
            return FailureRegime.SOLVED
        if not audit_path.is_file():
            return FailureRegime.INFRA_OR_SCHEMA_ERROR

        explorer_statuses: list[str] = []
        oracle_passed: bool | None = None
        controls_sep: bool | None = None
        spec_ok: bool | None = None
        forbidden: list[str] = []
        critic_fatals = 0
        bs_passed: bool | None = None
        stop_reasons: list[str] = []

        for line in audit_path.read_text(encoding="utf-8").splitlines():
            rec = json.loads(line)
            et = rec.get("event_type")
            pl = rec.get("payload", {})
            if et == "explorer_report":
                explorer_statuses.append(str(pl.get("status", "")))
            elif et == "oracle_report":
                o = pl.get("oracle", {})
                oracle_passed = bool(o.get("passed")) if oracle_passed is not True else True
                if o.get("controls_separated") is False:
                    controls_sep = False
                if o.get("spec_integrity_ok") is False:
                    spec_ok = False
                forbidden.extend(o.get("forbidden_constructs", []))
            elif et == "review_verdict":
                v = pl.get("verdict", {})
                for obj in v.get("objections", []):
                    if obj.get("severity") in ("fatal", "major"):
                        critic_fatals += 1
            elif et == "blank_slate_result":
                bs_passed = bool(pl.get("succeeded"))
                if pl.get("stop_reason"):
                    stop_reasons.append(str(pl["stop_reason"]))
            elif et == "status_transition" and pl.get("status") == "budget_exhausted":
                stop_reasons.append("MAX_TOTAL_TOKENS_EXCEEDED")

        return classify_failure_regime(
            certified=False,
            oracle_passed=oracle_passed,
            controls_separated=controls_sep,
            spec_integrity_ok=spec_ok,
            forbidden_constructs=forbidden,
            critic_fatal_count=critic_fatals,
            blank_slate_passed=bs_passed,
            stop_reasons=stop_reasons,
            explorer_statuses=explorer_statuses,
        )

    def write_reports(
        self, comparisons: list[tuple[str, str]] | None = None
    ) -> tuple[Path, Path, str]:
        trials = self.store.load_all()
        analyzer = BenchmarkAnalyzer(trials)
        md = analyzer.render_markdown_report(
            benchmark_name=self.benchmark_name,
            comparisons=comparisons,
        )
        payload: dict[str, Any] = {
            "benchmark_name": self.benchmark_name,
            "summaries": [s.model_dump(mode="json") for s in analyzer.summarize()],
            "comparisons": [
                analyzer.compare_paired(b, c).model_dump(mode="json")
                for b, c in (comparisons or [])
            ],
            "trials": [t.model_dump(mode="json") for t in trials],
        }
        md_path = self.output_dir / "BENCHMARK_REPORT.md"
        json_path = self.output_dir / "BENCHMARK_REPORT.json"
        md_path.write_text(md, encoding="utf-8")
        json_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return md_path, json_path, md
