"""Runs Gates 1 -> 2 -> 3 (Lean 4.36 + leanchecker + controls -> 5 blind read-only
failure-mode snipers -> statement-only Blank-Slate independent re-derivation) on the
3 Explorer proofs produced in `musta-force-live-02` with the corrected semicolon in
LOCKED_LEAN_SPEC.
"""

import json
import shutil
import subprocess
from pathlib import Path

PROJECT_ROOT = Path.cwd().resolve()
VENV_PYTHON = str(PROJECT_ROOT / ".venv" / "bin" / "python")
LEAN_BIN = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")


def bridge(cmd: str, payload: dict) -> dict:
    proc = subprocess.run(
        [VENV_PYTHON, "-m", "alpoge_verifier.workflow_bridge", cmd],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"workflow_bridge {cmd} failed (rc={proc.returncode}): {proc.stderr}\n{proc.stdout}"
        )
    return json.loads(proc.stdout)


GOAL = (
    "Prove or refute in full generality whether replacing dt by alpha*dt in Toro's "
    "k-stage MUSTA-FORCE scheme for linear advection has stability threshold 1 - 2^(1-k), "
    "and certify the true general-k theorems in pure core Lean 4.36.0."
)

LOCKED_LEAN_SPEC = """
def musta_D0 (nu : Rat) : Rat := (nu + 1 / nu) / 2
def musta_r (nu : Rat) : Rat := (1 - nu * nu) / 2

def musta_state (nu : Rat) : Nat → Rat × Rat
  | 0 => (0, 1)
  | l + 1 =>
      let (S, D) := musta_state nu l
      (S - nu * D, musta_r nu * D)

def musta_Deff (nu : Rat) (k : Nat) : Rat :=
  let (S, D) := musta_state nu (k - 1);
  -S + musta_D0 nu * D
""".strip()

SHARED_CONTROLS = [
    {
        "control_id": "CTRL_NEG_FALSE_C1_ALPHA_HALF",
        "name": "False stability claim at k=2, alpha=1/2, c=1",
        "role": "negative_counterexample",
        "description": "At k=2, c=1, alpha=1/2 (nu=1/2), musta_Deff (1/2) 2 = 31/32 < 1 = c.",
        "specification": "example : (1 : Rat) ≤ musta_Deff (1 / 2) 2 := by\n  decide",
        "expected_outcome": "must_fail_to_certify",
    },
    {
        "control_id": "CTRL_NEG_FALSE_K1_ALPHA_QUARTER",
        "name": "False stability claim at k=1 (FORCE), alpha=1/4, c=1/100",
        "role": "negative_counterexample",
        "description": "At k=1, c=1/100, alpha=1/4, (1/100) * musta_Deff (1/400) 1 > 2 > 1.",
        "specification": "example : (1 / 100 : Rat) * musta_Deff (1 / 400) 1 ≤ 1 := by\n  decide",
        "expected_outcome": "must_fail_to_certify",
    },
]

# Read the 3 primary Explorer reports from musta-force-live-02's audit log
prev_audit = PROJECT_ROOT / "runs_workflow" / "ledger" / "musta-force-live-02" / "audit_events.jsonl"
prev_work = PROJECT_ROOT / "runs_workflow" / "work" / "musta-force-live-02"

primary_candidates = []
for line in prev_audit.read_text(encoding="utf-8").splitlines():
    rec = json.loads(line)
    if rec["event_type"] == "explorer_report":
        rep = rec["payload"]
        seed_id = rep["seed_id"]
        claim = rep.get("candidate_claim")
        if claim:
            ws = prev_work / f"explorer_{seed_id}"
            primary_candidates.append((seed_id, claim, ws))

meta = bridge("schemas", {})
VERDICT_SCHEMA = meta["FailureModeVerdict"]
BLANK_SLATE_SCHEMA = meta["BlankSlateResult"]
FAILURE_MODES = meta["failure_modes"]

run_id = args.get("run_id", "musta-force-certified-01")
run_root = PROJECT_ROOT / "runs_workflow"
ledger_root = str((run_root / "ledger").resolve())
work_root = (run_root / "work" / run_id).resolve()
work_root.mkdir(parents=True, exist_ok=True)

saturation_history = []
irreducible_uncertainties = []
certified_summary = []

for idx, (seed_id, claim, ws) in enumerate(primary_candidates, start=1):
    cid = claim["claim_id"]
    phase(f"Gate 1 (Lean 4.36 + leanchecker + Controls): {cid}")
    oracle_report = bridge(
        "verify_lean",
        {
            "claim": claim,
            "workspace": str(ws),
            "locked_spec": LOCKED_LEAN_SPEC,
            "controls": SHARED_CONTROLS,
            "ledger_root": ledger_root,
            "run_id": run_id,
            "require_independent_checker": True,
        },
    )
    log(
        f"[{cid}] Oracle passed={oracle_report['passed']} | "
        f"target={oracle_report['target_verified']} | "
        f"controls_sep={oracle_report['controls_separated']} | "
        f"axioms={oracle_report['axioms_used']} | "
        f"diagnostics={oracle_report['diagnostics']}"
    )
    if not oracle_report["passed"]:
        continue

    lean_files = ["proof.lean"]
    artifact_contents = {
        "proof.lean": (ws / "proof.lean").read_text(encoding="utf-8", errors="replace")
    }

    phase(f"Gate 2 (5 Blind Read-Only Failure-Mode Snipers): {cid}")

    async def run_sniper(mode: dict):
        rp = bridge(
            "reviewer_prompt",
            {
                "claim": claim,
                "locked_spec": LOCKED_LEAN_SPEC,
                "artifact_contents": artifact_contents,
                "oracle_report": oracle_report,
                "controls": SHARED_CONTROLS,
                "mode": mode,
                "reviewer_pass": 1,
            },
        )
        return await agent(
            rp["system"] + "\n\n" + rp["prompt"],
            schema=VERDICT_SCHEMA,
            role=f"Blind {mode['mode_id']} ({cid})",
            type_name="blind_sniper_reviewer",
            model="flash",
        )

    verdicts = await parallel(FAILURE_MODES, run_sniper)
    rev_summary = bridge(
        "record_reviews",
        {
            "ledger_root": ledger_root,
            "run_id": run_id,
            "claim_id": cid,
            "pass_index": idx,
            "verdicts": verdicts,
        },
    )
    saturation_history.append(rev_summary["saturation_snapshot"])
    for u in rev_summary["irreducible_uncertainties"]:
        if u not in irreducible_uncertainties:
            irreducible_uncertainties.append(u)

    log(
        f"[{cid}] Blind panel cleared={rev_summary['cleared_modes']} | "
        f"fatal_or_major={len(rev_summary['fatal_or_major'])}"
    )
    if rev_summary["fatal_or_major"]:
        log(f"[{cid}] REJECTED by blind panel: {[o['summary'] for o in rev_summary['fatal_or_major']]}")
        continue

    phase(f"Gate 3 (Statement-Only Blank-Slate Re-derivation): {cid}")
    bs_ws = work_root / f"blank_slate_{cid}"
    bs_ws.mkdir(parents=True, exist_ok=True)
    bp = bridge(
        "blank_slater_prompt",
        {
            "ledger_root": ledger_root,
            "run_id": run_id,
            "claim": claim,
            "locked_spec": LOCKED_LEAN_SPEC,
            "controls": SHARED_CONTROLS,
        },
    )
    bs_prompt = (
        f"WORKSPACE DIRECTORY (brand new empty dir; write `repro.lean` ONLY here): {bs_ws}\n"
        f"LEAN 4 COMPILER PATH: {LEAN_BIN}\n"
        f"CRITICAL: Pure core Lean 4.36.0 ONLY (NO `import Mathlib`). Include the LOCKED CONTEXT SPEC "
        f"verbatim (including the `;` after `musta_state nu (k - 1);`) in `{bs_ws}/repro.lean`, "
        f"independently prove the key claimed theorem(s) from the formal statement alone, "
        f"and compile with `{LEAN_BIN} {bs_ws}/repro.lean` before calling `finish`.\n\n"
        + bp["system"]
        + "\n\n"
        + bp["prompt"]
    )
    bs_raw = await agent(
        bs_prompt,
        schema=BLANK_SLATE_SCHEMA,
        role=f"Blank Slater ({cid})",
        type_name="lean_prover_worker",
        model="inherit",
    )
    repro_files = [str(p.relative_to(bs_ws)) for p in sorted(bs_ws.glob("*.lean"))]
    repro_claim = dict(claim)
    repro_claim["artifact_files"] = repro_files
    repro_oracle = bridge(
        "verify_lean",
        {
            "claim": repro_claim,
            "workspace": str(bs_ws),
            "locked_spec": LOCKED_LEAN_SPEC,
            "controls": SHARED_CONTROLS,
            "require_independent_checker": True,
        },
    )
    esc = bridge(
        "record_blank_slate_and_escalate",
        {
            "ledger_root": ledger_root,
            "run_id": run_id,
            "claim": claim,
            "blank_slate": bs_raw,
            "repro_oracle": repro_oracle,
            "primary_oracle": oracle_report,
            "workspace": str(ws),
            "lean_files": lean_files,
            "cleared_modes": rev_summary["cleared_modes"],
        },
    )
    log(
        f"[{cid}] Blank-Slate certified={esc['certified']} | "
        f"repro_oracle_passed={repro_oracle['passed']} | diagnostics={repro_oracle['diagnostics']}"
    )
    if esc["certified"]:
        certified_summary.append(cid)

phase("Stage 5: Compile Human Expert Handover Dossier")
out = bridge(
    "compile_handover",
    {
        "ledger_root": ledger_root,
        "run_id": run_id,
        "goal": GOAL,
        "saturation_history": saturation_history,
        "irreducible_uncertainties": irreducible_uncertainties,
        "token_usage_summary": {"mode": "Antigravity run_workflow (subscription)", "certified": certified_summary},
    },
)
log(f"Saved Handover Dossier to: {out['md_path']}")
print(out["markdown_report"])
