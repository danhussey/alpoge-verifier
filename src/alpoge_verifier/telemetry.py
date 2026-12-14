"""Failure-Regime Telemetry and Statistical Iso-Token Swarm Benchmark Analytics.

Classifies every failed verification attempt into a concrete systems-engineering
failure regime (analogous to roofline profiling) and computes paired statistical
lift, iso-token efficiency, cold-vs-warm memory-bank gain, and non-regression checks.
"""

from __future__ import annotations

import math
from collections import Counter, defaultdict
from datetime import datetime, timezone
from enum import Enum
from typing import Any

from pydantic import BaseModel, Field


def _utc_now() -> datetime:
    return datetime.now(timezone.utc)


class FailureRegime(str, Enum):
    """Roofline-style failure classification for swarm harness diagnostics."""

    SOLVED = "solved"
    EXPLORATION_STARVED = "exploration_starved"
    CONTEXT_ROTTED = "context_rotted"
    SPEC_DRIFT = "spec_drift"
    CONTROL_OVERCERTIFIED = "control_overcertified"
    ORACLE_LOGIC_OR_SYNTAX_GAP = "oracle_logic_or_syntax_gap"
    CRITIC_REJECTED = "critic_rejected"
    BLANK_SLATE_FAILED = "blank_slate_failed"
    INFRA_OR_SCHEMA_ERROR = "infra_or_schema_error"


def classify_failure_regime(
    *,
    certified: bool,
    oracle_passed: bool | None = None,
    controls_separated: bool | None = None,
    spec_integrity_ok: bool | None = None,
    forbidden_constructs: list[str] | None = None,
    critic_fatal_count: int = 0,
    blank_slate_passed: bool | None = None,
    stop_reasons: list[str] | None = None,
    explorer_statuses: list[str] | None = None,
) -> FailureRegime:
    """Deterministically maps a trial's gate outcomes to a single primary failure regime."""
    if certified:
        return FailureRegime.SOLVED

    if any("EXCEEDED" in s for s in (stop_reasons or [])):
        return FailureRegime.CONTEXT_ROTTED

    statuses = explorer_statuses or []
    if statuses and all(s in ("null_result", "stalled", "vacuous") for s in statuses):
        return FailureRegime.EXPLORATION_STARVED

    if spec_integrity_ok is False or bool(forbidden_constructs):
        return FailureRegime.SPEC_DRIFT

    if controls_separated is False:
        return FailureRegime.CONTROL_OVERCERTIFIED

    if oracle_passed is False:
        return FailureRegime.ORACLE_LOGIC_OR_SYNTAX_GAP

    if critic_fatal_count > 0:
        return FailureRegime.CRITIC_REJECTED

    if blank_slate_passed is False:
        return FailureRegime.BLANK_SLATE_FAILED

    if oracle_passed is None and not statuses:
        return FailureRegime.INFRA_OR_SCHEMA_ERROR

    return FailureRegime.EXPLORATION_STARVED


class TrialRecord(BaseModel):
    """One atomic benchmark trial: (task_id, repeat_idx, model_tier, harness_name)."""

    task_id: str
    tier: int
    repeat_idx: int
    model_tier: str
    harness_name: str
    memory_mode: str = "cold"  # "cold" | "warm"
    certified: bool
    regime: FailureRegime
    total_tokens: int = 0
    worker_calls: int = 0
    wall_seconds: float = 0.0
    oracle_receipt_hash: str = ""
    notes: str = ""
    recorded_at: datetime = Field(default_factory=_utc_now)


class HarnessSummary(BaseModel):
    """Aggregated performance and roofline failure breakdown for one (model, harness)."""

    model_tier: str
    harness_name: str
    memory_mode: str
    total_trials: int
    solved_trials: int
    solve_rate: float
    tasks_solved_at_least_once: int
    total_tasks: int
    mean_tokens_per_trial: float
    tokens_per_certified_solve: float | None = None
    mean_wall_seconds: float
    regime_counts: dict[str, int] = Field(default_factory=dict)


class PairedComparison(BaseModel):
    """Paired statistical comparison between a candidate harness and a reference baseline."""

    baseline_key: str
    candidate_key: str
    paired_trials: int
    baseline_solve_rate: float
    candidate_solve_rate: float
    solve_rate_lift: float
    candidate_only_wins: int  # b: candidate solved, baseline failed
    baseline_only_wins: int  # c: baseline solved, candidate failed (regressions!)
    mcnemar_exact_p: float
    regressed_task_ids: list[str] = Field(default_factory=list)


def exact_mcnemar_two_sided_p(b: int, c: int) -> float:
    """Exact two-sided McNemar binomial test p-value for discordant pairs (b, c)."""
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    # Two-sided exact binomial probability under p = 0.5
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2**n)
    return min(1.0, 2.0 * tail)


class BenchmarkAnalyzer:
    """Computes iso-token lift, paired McNemar stats, regressions, and Markdown reports."""

    def __init__(self, trials: list[TrialRecord]) -> None:
        self.trials = trials

    @staticmethod
    def _key(t: TrialRecord) -> str:
        return f"{t.model_tier}::{t.harness_name}::{t.memory_mode}"

    def summarize(self) -> list[HarnessSummary]:
        grouped: dict[str, list[TrialRecord]] = defaultdict(list)
        for t in self.trials:
            grouped[self._key(t)].append(t)

        summaries: list[HarnessSummary] = []
        for key in sorted(grouped):
            rows = grouped[key]
            solved = sum(1 for r in rows if r.certified)
            total = len(rows)
            tasks = {r.task_id for r in rows}
            solved_tasks = {r.task_id for r in rows if r.certified}
            total_toks = sum(r.total_tokens for r in rows)
            mean_toks = total_toks / total if total else 0.0
            toks_per_solve = (total_toks / solved) if solved > 0 else None
            mean_wall = sum(r.wall_seconds for r in rows) / total if total else 0.0
            regimes = Counter(r.regime.value for r in rows)
            summaries.append(
                HarnessSummary(
                    model_tier=rows[0].model_tier,
                    harness_name=rows[0].harness_name,
                    memory_mode=rows[0].memory_mode,
                    total_trials=total,
                    solved_trials=solved,
                    solve_rate=solved / total if total else 0.0,
                    tasks_solved_at_least_once=len(solved_tasks),
                    total_tasks=len(tasks),
                    mean_tokens_per_trial=round(mean_toks, 1),
                    tokens_per_certified_solve=(
                        round(toks_per_solve, 1) if toks_per_solve is not None else None
                    ),
                    mean_wall_seconds=round(mean_wall, 2),
                    regime_counts=dict(sorted(regimes.items())),
                )
            )
        return summaries

    def compare_paired(self, baseline_key: str, candidate_key: str) -> PairedComparison:
        by_pair: dict[tuple[str, int], dict[str, TrialRecord]] = defaultdict(dict)
        for t in self.trials:
            k = self._key(t)
            if k in (baseline_key, candidate_key):
                by_pair[(t.task_id, t.repeat_idx)][k] = t

        paired = [
            (pair[baseline_key], pair[candidate_key])
            for pair in by_pair.values()
            if baseline_key in pair and candidate_key in pair
        ]
        n = len(paired)
        b_wins = sum(1 for base, cand in paired if cand.certified and not base.certified)
        c_losses = sum(1 for base, cand in paired if base.certified and not cand.certified)
        base_rate = sum(1 for base, _ in paired if base.certified) / n if n else 0.0
        cand_rate = sum(1 for _, cand in paired if cand.certified) / n if n else 0.0

        # Task-level regression: baseline solved a task at higher rate than candidate
        task_base: dict[str, list[bool]] = defaultdict(list)
        task_cand: dict[str, list[bool]] = defaultdict(list)
        for base, cand in paired:
            task_base[base.task_id].append(base.certified)
            task_cand[cand.task_id].append(cand.certified)
        regressed = sorted(
            tid
            for tid in task_base
            if (sum(task_cand[tid]) / len(task_cand[tid]))
            < (sum(task_base[tid]) / len(task_base[tid]))
        )

        return PairedComparison(
            baseline_key=baseline_key,
            candidate_key=candidate_key,
            paired_trials=n,
            baseline_solve_rate=base_rate,
            candidate_solve_rate=cand_rate,
            solve_rate_lift=cand_rate - base_rate,
            candidate_only_wins=b_wins,
            baseline_only_wins=c_losses,
            mcnemar_exact_p=round(exact_mcnemar_two_sided_p(b_wins, c_losses), 6),
            regressed_task_ids=regressed,
        )

    def render_markdown_report(
        self,
        *,
        benchmark_name: str,
        comparisons: list[tuple[str, str]] | None = None,
    ) -> str:
        summaries = self.summarize()
        lines = [
            f"# Step-Back Swarm Calibration Report: `{benchmark_name}`",
            "",
            "## 1. Harness Summary (Solve Rate, Compute & Wall Time)",
            "",
            "| Model | Harness | Memory | Solved / Total | Solve Rate | Tasks (>=1) | Mean Wall (s) | Tokens / Solve |",
            "| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |",
        ]
        for s in summaries:
            tps = f"{s.tokens_per_certified_solve:,.0f}" if s.tokens_per_certified_solve else "N/A"
            lines.append(
                f"| `{s.model_tier}` | `{s.harness_name}` | `{s.memory_mode}` | "
                f"{s.solved_trials}/{s.total_trials} | **{s.solve_rate:.1%}** | "
                f"{s.tasks_solved_at_least_once}/{s.total_tasks} | {s.mean_wall_seconds:.1f}s | {tps} |"
            )

        lines.extend(["", "## 2. Failure-Regime Roofline Breakdown", ""])
        for s in summaries:
            reg_str = ", ".join(f"`{k}`={v}" for k, v in s.regime_counts.items())
            lines.append(
                f"- **`{s.model_tier}::{s.harness_name}::{s.memory_mode}`:** {reg_str}"
            )

        if comparisons:
            lines.extend(["", "## 3. Paired Lift & Regression Analysis", ""])
            for base_k, cand_k in comparisons:
                comp = self.compare_paired(base_k, cand_k)
                lines.append(
                    f"- **`{cand_k}` vs `{base_k}`** (n={comp.paired_trials} paired trials): "
                    f"lift=**{comp.solve_rate_lift:+.1%}** "
                    f"(candidate-only wins={comp.candidate_only_wins}, "
                    f"regressions={comp.baseline_only_wins}, "
                    f"McNemar exact p={comp.mcnemar_exact_p:.4f})"
                    + (
                        f" — regressed tasks: `{comp.regressed_task_ids}`"
                        if comp.regressed_task_ids
                        else " — zero task regressions"
                    )
                )

        # Per-task matrix
        tasks = sorted({t.task_id for t in self.trials})
        keys = sorted({self._key(t) for t in self.trials})
        if tasks and keys:
            lines.extend(["", "## 4. Per-Task Solve Matrix", ""])
            header = "| Task | " + " | ".join(f"`{k}`" for k in keys) + " |"
            sep = "| :--- | " + " | ".join(":---:" for _ in keys) + " |"
            lines.extend([header, sep])
            for tid in tasks:
                cells = []
                for k in keys:
                    sub = [t for t in self.trials if t.task_id == tid and self._key(t) == k]
                    if not sub:
                        cells.append("—")
                    else:
                        ok = sum(1 for x in sub if x.certified)
                        reg = Counter(x.regime.value for x in sub if not x.certified)
                        detail = f" ({next(iter(reg))})" if ok < len(sub) and reg else ""
                        cells.append(f"{ok}/{len(sub)}{detail}")
                lines.append(f"| `{tid}` | " + " | ".join(cells) + " |")

        return "\n".join(lines) + "\n"
