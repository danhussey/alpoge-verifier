"""Epistemic Saturation Detector and Human Expert Handover Dossier compiler.

Implements Alpöge B.6:
'Stop when the loop saturates. After ten independent passes the model judged
that further internal review added no information and that the remaining
uncertainty could be resolved only by a human expert.'
"""

from __future__ import annotations

import re
from typing import Any

from .schemas import (
    CertifiedClaimCard,
    EpistemicStatus,
    FailureModeVerdict,
    HumanHandoverDossier,
    Objection,
    SaturationSnapshot,
)


def _normalize_signature(obj: Objection) -> str:
    tokens = re.findall(r"[a-z0-9_]+", f"{obj.mode_id} {obj.location} {obj.summary}".lower())
    return " ".join(sorted(set(tokens)))


def _jaccard(a: str, b: str) -> float:
    sa, sb = set(a.split()), set(b.split())
    if not sa or not sb:
        return 0.0
    return len(sa & sb) / len(sa | sb)


class SaturationMonitor:
    """Tracks marginal information gain across independent review passes."""

    def __init__(
        self,
        *,
        max_passes: int = 10,
        zero_novelty_streak_to_stop: int = 2,
        similarity_threshold: float = 0.65,
    ) -> None:
        self.max_passes = max_passes
        self.zero_novelty_streak_to_stop = zero_novelty_streak_to_stop
        self.similarity_threshold = similarity_threshold
        self._seen_signatures: list[str] = []
        self._zero_streak = 0
        self.history: list[SaturationSnapshot] = []
        self.irreducible_uncertainties: list[str] = []

    def _is_novel(self, sig: str) -> bool:
        return all(
            _jaccard(sig, prev) < self.similarity_threshold
            for prev in self._seen_signatures
        )

    def record_pass(
        self,
        pass_index: int,
        verdicts: list[FailureModeVerdict],
    ) -> SaturationSnapshot:
        all_objections = [obj for v in verdicts for obj in v.objections]
        novel_count = 0
        human_count = 0

        for obj in all_objections:
            if obj.severity == "human_irreducible":
                human_count += 1
                note = f"[{obj.mode_id}] ({obj.location}) {obj.summary}"
                if note not in self.irreducible_uncertainties:
                    self.irreducible_uncertainties.append(note)
                continue
            sig = _normalize_signature(obj)
            if self._is_novel(sig):
                novel_count += 1
                self._seen_signatures.append(sig)

        for v in verdicts:
            if v.residual_uncertainty.strip():
                note = f"[{v.mode_id}] {v.residual_uncertainty.strip()}"
                if note not in self.irreducible_uncertainties:
                    self.irreducible_uncertainties.append(note)

        if novel_count == 0:
            self._zero_streak += 1
        else:
            self._zero_streak = 0

        saturated = False
        reason = ""
        if self._zero_streak >= self.zero_novelty_streak_to_stop:
            saturated = True
            reason = (
                f"Zero novel actionable objections across {self._zero_streak} "
                f"consecutive independent passes (pass {pass_index})."
            )
        elif pass_index >= self.max_passes:
            saturated = True
            reason = f"Reached maximum independent review pass ceiling ({self.max_passes})."

        snap = SaturationSnapshot(
            pass_index=pass_index,
            total_objections_raised=len(all_objections),
            novel_objections_raised=novel_count,
            human_irreducible_objections=human_count,
            saturated=saturated,
            reason=reason,
        )
        self.history.append(snap)
        return snap


def compile_handover_dossier(
    *,
    run_id: str,
    goal: str,
    certified_claims: list[CertifiedClaimCard],
    outcome_counts: dict[str, int],
    dead_end_signatures: list[str],
    saturation_history: list[SaturationSnapshot],
    irreducible_uncertainties: list[str],
    token_usage_summary: dict[str, Any],
) -> HumanHandoverDossier:
    primary = [c for c in certified_claims if c.origin != "sideways_dual"]
    sideways = [c for c in certified_claims if c.origin == "sideways_dual"]

    killed = outcome_counts.get("killed_by_control", 0) + outcome_counts.get("vacuous", 0)
    nulls = outcome_counts.get("null_result", 0)
    status = EpistemicStatus.HANDED_OVER if certified_claims else EpistemicStatus.NULL_RESULT

    lines = [
        f"# Human Expert Handover Dossier (`{run_id}`)",
        "",
        f"**Research Goal:** {goal}",
        f"**Final Status:** `{status.value}`",
        "",
        "## 1. Machine-Certified Claims",
    ]
    if not certified_claims:
        lines.append(
            "- **No claim survived full verification.** (Honest null result per epistemic contract.)"
        )
    else:
        for card in certified_claims:
            lines.extend(
                [
                    f"### `{card.claim_id}` — {card.title} (`{card.origin}`)",
                    f"- **Oracle:** `{card.oracle_name}` | **Receipt SHA-256:** `{card.receipt_hash[:16]}...`",
                    f"- **Blank-Slate Independent Re-derivation:** `{card.blank_slate_reproved}`",
                    f"- **Blind Failure Modes Cleared:** {', '.join(card.cleared_failure_modes) or 'none'}",
                    f"- **Snapshot:** `{card.artifact_snapshot_dir}`",
                    f"- **Formal Statement:**\n```text\n{card.formal_statement.strip()}\n```",
                    f"- **Assumptions:** {', '.join(card.assumptions) or 'none declared'}",
                    f"- **Interface Summary:** {card.interface_summary}",
                    "",
                ]
            )

    lines.extend(
        [
            "## 2. Branch Attrition & Control Discipline",
            f"- Branches killed by controls / vacuity: **{killed}**",
            f"- Honest null results reported: **{nulls}**",
        ]
    )
    if dead_end_signatures:
        lines.append("- Recorded dead-end signatures:")
        for sig in dead_end_signatures:
            lines.append(f"  - {sig}")

    lines.extend(["", "## 3. Review Saturation Trace"])
    if saturation_history:
        for snap in saturation_history:
            lines.append(
                f"- Pass {snap.pass_index}: total_objections={snap.total_objections_raised}, "
                f"novel={snap.novel_objections_raised}, human_irreducible={snap.human_irreducible_objections}, "
                f"saturated={snap.saturated}"
                + (f" ({snap.reason})" if snap.reason else "")
            )
    else:
        lines.append("- No review passes triggered (no candidate survived Gate 1 Oracle).")

    lines.extend(
        [
            "",
            "## 4. Irreducible Uncertainties for Human Expert Review",
        ]
    )
    if irreducible_uncertainties:
        for item in irreducible_uncertainties:
            lines.append(f"- {item}")
    else:
        lines.append(
            "- Verify correspondence between the locked formal statement and intended human mathematical/scientific definitions."
        )

    lines.extend(
        [
            "",
            "## 5. Compute & Token Accounting",
            f"- Total tokens: `{token_usage_summary.get('total_tokens', 0)}` "
            f"(prompt={token_usage_summary.get('prompt_tokens', 0)}, "
            f"candidates={token_usage_summary.get('candidate_tokens', 0)}, "
            f"thoughts={token_usage_summary.get('thought_tokens', 0)})",
        ]
    )

    return HumanHandoverDossier(
        run_id=run_id,
        goal=goal,
        status=status,
        certified_claims=primary,
        sideways_claims_discovered=sideways,
        killed_branch_count=killed,
        null_result_count=nulls,
        dead_end_signatures=dead_end_signatures,
        saturation_history=saturation_history,
        irreducible_human_uncertainties=irreducible_uncertainties,
        token_usage_summary=token_usage_summary,
        markdown_report="\n".join(lines),
    )
