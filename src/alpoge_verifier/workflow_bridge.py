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

from .contracts import (
    blank_slater_system_instructions,
    blind_reviewer_system_instructions,
    build_blank_slater_prompt,
    build_blind_reviewer_prompt,
    build_explorer_prompt,
    explorer_system_instructions,
)
from .ledger import ClaimLedger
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
