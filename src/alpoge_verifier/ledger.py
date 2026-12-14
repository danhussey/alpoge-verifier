"""Disk-backed Epistemic Claim Ledger (SQLite + JSONL audit trail + artifact snapshots).

Key context-hygiene invariant:
- ALL worker attempts (including NULL_RESULT, KILLED_BY_CONTROL, failed oracles)
  are logged in the audit store for transparency and dead-end deduplication.
- ONLY CertifiedClaimCards (and 1-line dead-end signatures) are exposed to the
  higher-tier Executive context.
"""

from __future__ import annotations

import json
import shutil
import sqlite3
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from .schemas import (
    BlankSlateResult,
    CertifiedClaimCard,
    EpistemicStatus,
    ExplorerReport,
    FailureModeVerdict,
    OracleReport,
)


def _utc_iso() -> str:
    return datetime.now(timezone.utc).isoformat()


class ClaimLedger:
    """Persistent store for certified claims, audit events, and artifact snapshots."""

    def __init__(self, root_dir: Path, run_id: str) -> None:
        self.root_dir = Path(root_dir).resolve()
        self.run_id = run_id
        self.run_dir = self.root_dir / run_id
        self.snapshots_dir = self.run_dir / "certified_snapshots"
        self.audit_log_path = self.run_dir / "audit_events.jsonl"
        self.db_path = self.run_dir / "ledger.sqlite3"

        self.run_dir.mkdir(parents=True, exist_ok=True)
        self.snapshots_dir.mkdir(parents=True, exist_ok=True)
        self._init_db()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(self.db_path)
        conn.row_factory = sqlite3.Row
        return conn

    def _init_db(self) -> None:
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS certified_claims (
                    claim_id TEXT PRIMARY KEY,
                    origin TEXT NOT NULL,
                    title TEXT NOT NULL,
                    receipt_hash TEXT NOT NULL,
                    card_json TEXT NOT NULL,
                    certified_at TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS branch_outcomes (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    seed_id TEXT NOT NULL,
                    status TEXT NOT NULL,
                    first_unjustified_step TEXT NOT NULL,
                    dead_end_signature TEXT,
                    created_at TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS review_verdicts (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    claim_id TEXT NOT NULL,
                    mode_id TEXT NOT NULL,
                    pass_index INTEGER NOT NULL,
                    decision TEXT NOT NULL,
                    verdict_json TEXT NOT NULL,
                    created_at TEXT NOT NULL
                );
                """
            )

    def _append_audit(self, event_type: str, payload: dict[str, Any]) -> None:
        record = {
            "timestamp": _utc_iso(),
            "run_id": self.run_id,
            "event_type": event_type,
            "payload": payload,
        }
        with self.audit_log_path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(record, default=str) + "\n")

    def record_explorer_report(self, report: ExplorerReport) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO branch_outcomes
                    (seed_id, status, first_unjustified_step, dead_end_signature, created_at)
                VALUES (?, ?, ?, ?, ?)
                """,
                (
                    report.seed_id,
                    report.status,
                    report.first_unjustified_step,
                    report.dead_end_signature,
                    _utc_iso(),
                ),
            )
        self._append_audit("explorer_report", report.model_dump(mode="json"))

    def record_oracle_report(self, claim_id: str, oracle: OracleReport) -> None:
        self._append_audit(
            "oracle_report",
            {"claim_id": claim_id, "oracle": oracle.model_dump(mode="json")},
        )

    def record_review_verdict(self, claim_id: str, verdict: FailureModeVerdict) -> None:
        with self._connect() as conn:
            conn.execute(
                """
                INSERT INTO review_verdicts
                    (claim_id, mode_id, pass_index, decision, verdict_json, created_at)
                VALUES (?, ?, ?, ?, ?, ?)
                """,
                (
                    claim_id,
                    verdict.mode_id,
                    verdict.reviewer_pass,
                    verdict.decision,
                    verdict.model_dump_json(),
                    _utc_iso(),
                ),
            )
        self._append_audit(
            "review_verdict",
            {"claim_id": claim_id, "verdict": verdict.model_dump(mode="json")},
        )

    def record_blank_slate(self, result: BlankSlateResult) -> None:
        self._append_audit("blank_slate_result", result.model_dump(mode="json"))

    def record_status_event(self, claim_id: str, status: EpistemicStatus, detail: str) -> None:
        if status == EpistemicStatus.KILLED_BY_CONTROL:
            with self._connect() as conn:
                conn.execute(
                    """
                    INSERT INTO branch_outcomes
                        (seed_id, status, first_unjustified_step, dead_end_signature, created_at)
                    VALUES (?, ?, ?, ?, ?)
                    """,
                    (
                        claim_id,
                        "killed_by_control",
                        "Oracle detected negative-control over-certification.",
                        f"{claim_id}: {detail}",
                        _utc_iso(),
                    ),
                )
        self._append_audit(
            "status_transition",
            {"claim_id": claim_id, "status": status.value, "detail": detail},
        )

    def snapshot_artifacts(self, claim_id: str, source_dir: Path, files: list[str]) -> Path:
        """Copies verified claim artifacts into an immutable snapshot directory."""
        dest_dir = self.snapshots_dir / claim_id
        if dest_dir.exists():
            shutil.rmtree(dest_dir)
        dest_dir.mkdir(parents=True, exist_ok=True)
        for rel in files:
            src = (source_dir / rel).resolve()
            if not src.exists():
                continue
            # Guard against path traversal outside source_dir
            if source_dir.resolve() not in src.parents and src != source_dir.resolve():
                raise ValueError(f"Refusing to snapshot path outside workspace: {rel}")
            dst = dest_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
        return dest_dir

    def escalate_certified_claim(self, card: CertifiedClaimCard) -> None:
        """Promotes a fully verified, critic-cleared claim into the Executive ledger."""
        with self._connect() as conn:
            conn.execute(
                """
                INSERT OR REPLACE INTO certified_claims
                    (claim_id, origin, title, receipt_hash, card_json, certified_at)
                VALUES (?, ?, ?, ?, ?, ?)
                """,
                (
                    card.claim_id,
                    card.origin,
                    card.title,
                    card.receipt_hash,
                    card.model_dump_json(),
                    card.certified_at.isoformat(),
                ),
            )
        self._append_audit("certified_escalation", card.model_dump(mode="json"))

    def get_certified_cards(self) -> list[CertifiedClaimCard]:
        """Returns ONLY compressed, certified cards for higher-tier contexts."""
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT card_json FROM certified_claims ORDER BY certified_at ASC"
            ).fetchall()
        return [CertifiedClaimCard.model_validate_json(r["card_json"]) for r in rows]

    def get_dead_end_signatures(self, limit: int = 20) -> list[str]:
        """Returns compact deduplicated dead-end signatures for Blank Slaters."""
        with self._connect() as conn:
            rows = conn.execute(
                """
                SELECT DISTINCT dead_end_signature
                FROM branch_outcomes
                WHERE dead_end_signature IS NOT NULL AND dead_end_signature != ''
                ORDER BY id DESC
                LIMIT ?
                """,
                (limit,),
            ).fetchall()
        return [r["dead_end_signature"] for r in rows]

    def get_outcome_counts(self) -> dict[str, int]:
        with self._connect() as conn:
            rows = conn.execute(
                "SELECT status, COUNT(*) AS n FROM branch_outcomes GROUP BY status"
            ).fetchall()
        return {r["status"]: int(r["n"]) for r in rows}
