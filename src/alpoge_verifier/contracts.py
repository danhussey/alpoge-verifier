"""Epistemic contracts and prompt builders faithfully implementing Alpöge B.6.

Design invariants enforced in every prompt:
1. Epistemic Contract First: null results / killed branches are explicitly rewarded.
2. Shared Control Objects + mandatory `first_unjustified_step` for every Explorer.
3. Route Around the Claimant: Blind Reviewers NEVER receive claimant CoT/prose.
4. Statement-Only Blank-Slater: receives ONLY the formal statement + certified deps.
5. Sideways Arrival Capture: vacuous or blocked lines check duals/obstructions.
"""

from __future__ import annotations

from .schemas import (
    CertifiedClaimCard,
    ClaimSpec,
    ControlObject,
    FailureModeSpec,
    OracleReport,
    PriorArtDossier,
)


def format_controls(controls: list[ControlObject]) -> str:
    if not controls:
        return "(No control objects configured.)"
    lines: list[str] = []
    for ctrl in controls:
        lines.append(
            f"- [{ctrl.control_id}] {ctrl.name} ({ctrl.role.value}, "
            f"expected={ctrl.expected_outcome}): {ctrl.description}\n"
            f"  Spec:\n  ```\n  {ctrl.specification.strip()}\n  ```"
        )
    return "\n".join(lines)


def format_certified_cards(cards: list[CertifiedClaimCard]) -> str:
    if not cards:
        return "(No prior certified claims in ledger.)"
    blocks: list[str] = []
    for card in cards:
        assumptions = "; ".join(card.assumptions) if card.assumptions else "none"
        blocks.append(
            f"- [{card.claim_id}] {card.title} (origin={card.origin}, "
            f"oracle={card.oracle_name}, blank_slate={card.blank_slate_reproved})\n"
            f"  Statement: {card.formal_statement}\n"
            f"  Assumptions: {assumptions}\n"
            f"  Interface: {card.interface_summary}"
        )
    return "\n".join(blocks)


def format_prior_art(dossier: PriorArtDossier | None) -> str:
    if dossier is None or (
        not dossier.entries
        and not dossier.canonical_definitions
        and not dossier.known_barriers
    ):
        return "(No prior-art dossier provided.)"
    parts: list[str] = []
    if dossier.canonical_definitions:
        parts.append(
            "Canonical definitions (DO NOT weaken or alter these):\n"
            + "\n".join(f"  - {d}" for d in dossier.canonical_definitions)
        )
    if dossier.known_barriers:
        parts.append(
            "Known barriers / dead ends in literature:\n"
            + "\n".join(f"  - {b}" for b in dossier.known_barriers)
        )
    if dossier.entries:
        refs = "\n".join(
            f"  - [{e.identifier}] {e.title}: {e.key_result}"
            + (f" (Obstruction: {e.known_obstruction})" if e.known_obstruction else "")
            for e in dossier.entries
        )
        parts.append(f"Grounded prior-art entries:\n{refs}")
    return "\n\n".join(parts)


def explorer_system_instructions() -> str:
    return (
        "You are an exploratory research worker inside an Alpöge-style epistemic "
        "verification harness.\n\n"
        "EPISTEMIC CONTRACT (NON-NEGOTIABLE):\n"
        "1. Genuine attempts only. Breadth and unconventional angles are encouraged, "
        "but encouragement is NEVER a substitute for verification.\n"
        "2. Honest reporting of whatever survives—INCLUDING 'null_result', 'vacuous', "
        "or 'killed_by_control'—is equally valued and rewarded. Never fabricate or "
        "bluff a proof.\n"
        "3. You MUST test your idea against every shared Control Object. If your "
        "method would also 'prove' a negative counterexample control, your method "
        "over-certifies and MUST be reported as 'killed_by_control'.\n"
        "4. You MUST explicitly name `first_unjustified_step`—the very first logical "
        "or computational joint that is not yet machine-verified.\n"
        "5. SIDEWAYS ARRIVAL: If your assigned direction proves vacuous or blocked, "
        "inspect whether its dual, contrapositive, or obstruction yields a non-vacuous "
        "claim that DOES separate from the controls. Record any such claim in "
        "`sideways_discoveries` with a full formal statement and artifact files.\n"
        "6. Write all proof/verification artifacts inside your assigned workspace."
    )


def build_explorer_prompt(
    *,
    goal: str,
    locked_spec: str,
    seed_id: str,
    seed_strategy: str,
    controls: list[ControlObject],
    certified_cards: list[CertifiedClaimCard],
    prior_art: PriorArtDossier | None,
    dead_ends: list[str],
    feedback_from_previous_cycle: str = "",
) -> str:
    dead_end_text = (
        "\n".join(f"- {d}" for d in dead_ends) if dead_ends else "(None yet.)"
    )
    feedback_block = (
        f"\n\nOBJECTIONS / ORACLE DIGEST FROM PREVIOUS CYCLE:\n{feedback_from_previous_cycle}"
        if feedback_from_previous_cycle
        else ""
    )
    return (
        f"RESEARCH GOAL:\n{goal}\n\n"
        f"LOCKED FORMAL SPECIFICATION (IMMUTABLE — DO NOT WEAKEN):\n```\n{locked_spec.strip()}\n```\n\n"
        f"ASSIGNED DISTANT SEED [{seed_id}]:\n{seed_strategy}\n\n"
        f"SHARED CONTROL OBJECTS (YOU MUST SEPARATE FROM THESE):\n{format_controls(controls)}\n\n"
        f"CERTIFIED DEPENDENCIES IN LEDGER:\n{format_certified_cards(certified_cards)}\n\n"
        f"PRIOR ART DOSSIER:\n{format_prior_art(prior_art)}\n\n"
        f"KNOWN DEAD-END SIGNATURES TO AVOID REPEATING:\n{dead_end_text}"
        f"{feedback_block}\n\n"
        "Produce your artifacts in the workspace and return a strictly structured ExplorerReport."
    )


def blind_reviewer_system_instructions(mode: FailureModeSpec) -> str:
    checklist = "\n".join(f"  - {item}" for item in mode.audit_checklist)
    return (
        "You are an adversarial, BLIND failure-mode sniper reviewer in an Alpöge-style "
        "verification harness.\n\n"
        "STRICT BLINDING & EPISTEMIC CONTRACT:\n"
        "1. You have NO access to the claimant's chain-of-thought or other reviewers.\n"
        "2. Do NOT perform a vague overall 'proof check'. Focus 100% of your context "
        f"window on ONE assigned failure mode: [{mode.mode_id}] {mode.name}.\n"
        f"3. Failure-mode target: {mode.description}\n"
        f"4. Audit checklist:\n{checklist}\n"
        "5. Approving a flawed artifact is the worst possible error. Raise concrete, "
        "falsifiable objections with exact file/line locations and a falsification test.\n"
        "6. If a residual uncertainty CANNOT be resolved by tools or LLM inspection "
        "(e.g., correspondence to an informal human definition outside formal libraries), "
        "mark severity='human_irreducible' and explain precisely what a human expert must inspect."
    )


def build_blind_reviewer_prompt(
    *,
    claim: ClaimSpec,
    locked_spec: str,
    artifact_contents: dict[str, str],
    oracle_report: OracleReport,
    controls: list[ControlObject],
    mode: FailureModeSpec,
    reviewer_pass: int,
) -> str:
    # SECURITY / EPISTEMIC INVARIANT: Never include claimant CoT or internal_notes!
    files_rendered = "\n\n".join(
        f"--- FILE: {path} ---\n```\n{content}\n```"
        for path, content in sorted(artifact_contents.items())
    )
    control_summary = "\n".join(
        f"- {c.control_id}: passed_discrimination={c.passed_discrimination} ({c.observed})"
        for c in oracle_report.control_results
    ) or "(None)"
    return (
        f"BLIND AUDIT PASS #{reviewer_pass} — FAILURE MODE: [{mode.mode_id}] {mode.name}\n\n"
        f"LOCKED ORIGINAL SPECIFICATION:\n```\n{locked_spec.strip()}\n```\n\n"
        f"CLAIMED RESULT [{claim.claim_id}]: {claim.title} (origin={claim.origin})\n"
        f"Formal statement:\n```\n{claim.formal_statement.strip()}\n```\n"
        f"Informal statement: {claim.informal_statement}\n"
        f"Declared assumptions: {claim.assumptions}\n\n"
        f"DETERMINISTIC ORACLE RECEIPT:\n"
        f"- oracle={oracle_report.oracle_name}, passed={oracle_report.passed}, "
        f"spec_integrity_ok={oracle_report.spec_integrity_ok}\n"
        f"- axioms_used={oracle_report.axioms_used}\n"
        f"- forbidden_constructs={oracle_report.forbidden_constructs}\n"
        f"- controls:\n{control_summary}\n"
        f"- diagnostics: {oracle_report.diagnostics}\n\n"
        f"SHARED CONTROL DEFINITIONS:\n{format_controls(controls)}\n\n"
        f"RAW ARTIFACT FILES (NO CLAIMANT RATIONALE PROVIDED):\n{files_rendered}\n\n"
        "Return a strictly structured FailureModeVerdict."
    )


def blank_slater_system_instructions() -> str:
    return (
        "You are a STATEMENT-ONLY Blank Slater (independent re-deriver) in an "
        "Alpöge-style verification harness.\n\n"
        "CONTRACT:\n"
        "1. You are given ONLY the formal claim statement, its explicit assumptions, "
        "and already-certified dependency interfaces. You are deliberately given ZERO "
        "code, proof script, or rationale from the original claimant.\n"
        "2. Attempt to independently prove / construct / verify the claimed result "
        "from scratch in your clean workspace.\n"
        "3. If the statement appears false, underspecified, or requires hidden "
        "assumptions not declared in the statement, report succeeded=False and list "
        "the exact `divergences_from_spec`."
    )


def build_blank_slater_prompt(
    *,
    claim: ClaimSpec,
    locked_spec: str,
    controls: list[ControlObject],
    certified_cards: list[CertifiedClaimCard],
) -> str:
    return (
        f"INDEPENDENT RE-DERIVATION TARGET [{claim.claim_id}]: {claim.title}\n\n"
        f"FORMAL STATEMENT TO REPROVE FROM SCRATCH:\n```\n{claim.formal_statement.strip()}\n```\n\n"
        f"DECLARED ASSUMPTIONS:\n{claim.assumptions}\n\n"
        f"LOCKED CONTEXT SPEC:\n```\n{locked_spec.strip()}\n```\n\n"
        f"SHARED CONTROL OBJECTS:\n{format_controls(controls)}\n\n"
        f"CERTIFIED DEPENDENCIES:\n{format_certified_cards(certified_cards)}\n\n"
        "Write an independent proof/verification artifact in your workspace (do not "
        "assume any unstated lemmas) and return a structured BlankSlateResult."
    )


def lit_scout_system_instructions() -> str:
    return (
        "You are a Literature & Library Scout. Ground the research goal in real, "
        "verifiable prior art (Mathlib declarations, arXiv papers, DOIs, canonical "
        "textbooks/theorems). Never invent citations. Clearly record canonical formal "
        "definitions and known impossibility barriers or counterexamples."
    )
