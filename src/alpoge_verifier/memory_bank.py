"""Persistent Cross-Run Certified Memory Bank (Zero-Poisoning Epistemic Ratchet).

Design invariants:
1. Strict Admission Gate: ONLY `CertifiedClaimCard`s backed by a deterministic
   Oracle receipt hash, cleared blind failure modes, and (by default) independent
   Blank-Slate re-derivation may enter the certified library. Unverified claims
   are rejected so false positives (epsilon_FP) cannot poison downstream swarms.
2. Separate Dead-End Bank: Failed branches and control-killed strategies are
   stored separately as compact dead-end signatures so future Explorers avoid
   redundant work without confusing dead ends with certified theorems.
3. Surgical Context Retrieval: Retrieves only top-k relevant certified interfaces
   (plus optional verified helper snippets) as a `PriorArtDossier` to keep
   worker context windows small and sharp.
"""

from __future__ import annotations

import json
import re
import sqlite3
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from .schemas import CertifiedClaimCard, PriorArtDossier, PriorArtEntry


def _utc_iso() -> str:
    return datetime.now(timezone.utc).isoformat()


def _tokenize(text: str) -> set[str]:
    return {
        tok
        for tok in re.findall(r"[a-z0-9_]+", text.lower())
        if len(tok) >= 2
    }


class CertifiedMemoryBank:
    """Cross-run SQLite store of machine-certified claims and dead-end signatures."""

    def __init__(self, db_path: Path) -> None:
        self.db_path = Path(db_path).resolve()
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._init_db()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(self.db_path)
        conn.row_factory = sqlite3.Row
        return conn

    def _init_db(self) -> None:
        with self._connect() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS certified_memory (
                    claim_id TEXT PRIMARY KEY,
                    domain TEXT NOT NULL,
                    title TEXT NOT NULL,
                    formal_statement TEXT NOT NULL,
                    interface_summary TEXT NOT NULL,
                    oracle_name TEXT NOT NULL,
                    receipt_hash TEXT NOT NULL,
                    blank_slate_reproved INTEGER NOT NULL,
                    tags_json TEXT NOT NULL,
                    reusable_snippet TEXT NOT NULL,
                    card_json TEXT NOT NULL,
                    source_run_id TEXT NOT NULL,
                    ingested_at TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS dead_end_memory (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    domain TEXT NOT NULL,
                    signature TEXT NOT NULL UNIQUE,
                    source_run_id TEXT NOT NULL,
                    recorded_at TEXT NOT NULL
                );
                """
            )

    def admit_certified_card(
        self,
        card: CertifiedClaimCard,
        *,
        domain: str = "formal_math_cs",
        source_run_id: str = "unknown",
        tags: list[str] | None = None,
        reusable_snippet: str = "",
        require_blank_slate: bool = True,
        min_cleared_modes: int = 1,
    ) -> bool:
        """Admits a CertifiedClaimCard only if it satisfies the zero-poisoning gate."""
        if not card.receipt_hash.strip():
            raise ValueError(f"Refusing admission for {card.claim_id}: missing oracle receipt_hash.")
        if len(card.cleared_failure_modes) < min_cleared_modes:
            raise ValueError(
                f"Refusing admission for {card.claim_id}: needs >= {min_cleared_modes} "
                f"cleared blind failure modes, got {len(card.cleared_failure_modes)}."
            )
        if require_blank_slate and not card.blank_slate_reproved:
            raise ValueError(
                f"Refusing admission for {card.claim_id}: blank_slate_reproved is False."
            )

        with self._connect() as conn:
            conn.execute(
                """
                INSERT OR REPLACE INTO certified_memory
                    (claim_id, domain, title, formal_statement, interface_summary,
                     oracle_name, receipt_hash, blank_slate_reproved, tags_json,
                     reusable_snippet, card_json, source_run_id, ingested_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    card.claim_id,
                    domain,
                    card.title,
                    card.formal_statement,
                    card.interface_summary,
                    card.oracle_name,
                    card.receipt_hash,
                    1 if card.blank_slate_reproved else 0,
                    json.dumps(sorted(set(tags or []))),
                    reusable_snippet,
                    card.model_dump_json(),
                    source_run_id,
                    _utc_iso(),
                ),
            )
        return True

    def record_dead_end(
        self,
        signature: str,
        *,
        domain: str = "formal_math_cs",
        source_run_id: str = "unknown",
    ) -> None:
        cleaned = signature.strip()
        if not cleaned:
            return
        with self._connect() as conn:
            conn.execute(
                """
                INSERT OR IGNORE INTO dead_end_memory
                    (domain, signature, source_run_id, recorded_at)
                VALUES (?, ?, ?, ?)
                """,
                (domain, cleaned, source_run_id, _utc_iso()),
            )

    def ingest_handover_dossier_json(
        self,
        dossier_json_path: Path,
        *,
        domain: str = "formal_math_cs",
        require_blank_slate: bool = True,
        min_cleared_modes: int = 1,
    ) -> dict[str, int]:
        """Ingests all certified claims and dead ends from a saved HANDOVER_DOSSIER.json."""
        data = json.loads(Path(dossier_json_path).read_text(encoding="utf-8"))
        run_id = str(data.get("run_id", dossier_json_path.parent.name))
        admitted = 0
        skipped = 0

        all_cards = list(data.get("certified_claims", [])) + list(
            data.get("sideways_claims_discovered", [])
        )
        for raw_card in all_cards:
            card = CertifiedClaimCard.model_validate(raw_card)
            try:
                self.admit_certified_card(
                    card,
                    domain=domain,
                    source_run_id=run_id,
                    tags=[card.origin, card.oracle_name],
                    require_blank_slate=require_blank_slate,
                    min_cleared_modes=min_cleared_modes,
                )
                admitted += 1
            except ValueError:
                skipped += 1

        dead_ends_added = 0
        for sig in data.get("dead_end_signatures", []):
            self.record_dead_end(str(sig), domain=domain, source_run_id=run_id)
            dead_ends_added += 1

        return {"admitted": admitted, "skipped": skipped, "dead_ends": dead_ends_added}

    def list_certified(self, *, domain: str | None = None) -> list[dict[str, Any]]:
        with self._connect() as conn:
            if domain:
                rows = conn.execute(
                    "SELECT * FROM certified_memory WHERE domain = ? ORDER BY ingested_at ASC",
                    (domain,),
                ).fetchall()
            else:
                rows = conn.execute(
                    "SELECT * FROM certified_memory ORDER BY ingested_at ASC"
                ).fetchall()
        return [dict(r) for r in rows]

    def count(self) -> dict[str, int]:
        with self._connect() as conn:
            c_cert = conn.execute("SELECT COUNT(*) FROM certified_memory").fetchone()[0]
            c_dead = conn.execute("SELECT COUNT(*) FROM dead_end_memory").fetchone()[0]
        return {"certified_claims": int(c_cert), "dead_ends": int(c_dead)}

    def retrieve_prior_art(
        self,
        goal: str,
        *,
        domain: str = "formal_math_cs",
        tags: list[str] | None = None,
        max_entries: int = 5,
        max_dead_ends: int = 5,
        include_snippets: bool = True,
    ) -> PriorArtDossier:
        """Retrieves compact, relevant certified claims & dead ends into a PriorArtDossier."""
        query_tokens = _tokenize(goal) | {t.lower() for t in (tags or [])}
        rows = self.list_certified(domain=domain)

        scored: list[tuple[float, dict[str, Any]]] = []
        for row in rows:
            doc_tokens = _tokenize(
                f"{row['claim_id']} {row['title']} {row['formal_statement']} "
                f"{row['interface_summary']} {row['tags_json']}"
            )
            overlap = len(query_tokens & doc_tokens)
            # Small recency/tag boost so foundational lemmas with matching tags surface cleanly
            tag_set = set(json.loads(row["tags_json"]))
            tag_bonus = 2.0 * len({t.lower() for t in (tags or [])} & {t.lower() for t in tag_set})
            score = float(overlap) + tag_bonus
            if score > 0 or not query_tokens:
                scored.append((score, row))

        scored.sort(key=lambda item: (-item[0], item[1]["claim_id"]))
        top_rows = [r for _, r in scored[:max_entries]]

        entries: list[PriorArtEntry] = []
        canonical_defs: list[str] = []
        for row in top_rows:
            snippet = row["reusable_snippet"].strip()
            key_res = row["formal_statement"].strip()
            if include_snippets and snippet:
                canonical_defs.append(
                    f"[Verified Memory Bank `{row['claim_id']}` (receipt {row['receipt_hash'][:12]})]:\n{snippet}"
                )
            entries.append(
                PriorArtEntry(
                    identifier=f"memory_bank:{row['claim_id']}@{row['receipt_hash'][:12]}",
                    title=row["title"],
                    key_result=f"{key_res} — {row['interface_summary']}",
                    verified_source=True,
                )
            )

        with self._connect() as conn:
            dead_rows = conn.execute(
                "SELECT signature FROM dead_end_memory WHERE domain = ? ORDER BY id DESC LIMIT ?",
                (domain, max_dead_ends),
            ).fetchall()
        known_barriers = [str(r["signature"]) for r in dead_rows]

        return PriorArtDossier(
            goal=goal,
            entries=entries,
            canonical_definitions=canonical_defs,
            known_barriers=known_barriers,
        )
