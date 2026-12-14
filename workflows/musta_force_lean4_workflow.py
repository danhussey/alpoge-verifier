"""Stdlib-only Antigravity `run_workflow` script executing the live Alpöge
verification harness on Toro's MUSTA-FORCE linear advection stability conjecture.

Runs on the user's Antigravity subscription plan via `run_workflow`, delegating
deterministic Lean 4.36.0 + `leanchecker` + `ClaimLedger` + Pydantic schema checks
to `.venv/bin/python -m alpoge_verifier.workflow_bridge`.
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
        raise RuntimeError(f"workflow_bridge {cmd} failed (rc={proc.returncode}): {proc.stderr}\n{proc.stdout}")
    return json.loads(proc.stdout)


GOAL = (
    "Investigate the conjecture: 'In Toro's MUSTA (Multi-Staging approach) to the "
    "FORCE (First-Order Centered) algorithm, the values of alpha that make a "
    "multi-staged FORCE scheme stable for the linear advection problem when replacing "
    "delta t by alpha * delta t appears empirically to be 1 - 2^(1 - k), where k is "
    "the number of stages (k = 1..5). Prove the relation in full generality.'\n\n"
    "EPISTEMIC DIRECTIVE: Do NOT bluff or force a false proof! Using Toro's canonical "
    "2-cell MUSTA-FORCE linear advection recurrence in pure core Lean 4.36.0 (Rat/Int/Nat, "
    "zero Mathlib, zero sorry), establish what is ACTUALLY true and machine-verifiable:\n"
    "1. Test the conjecture honestly against canonical 2-cell MUSTA-FORCE.\n"
    "2. Formalize and prove in Lean 4.36.0 the EXACT general-k recurrence closed form, "
    "stability bounds, concrete counterexamples/refutation of 1 - 2^(1-k) where it fails, "
    "AND sideways/dual theorems showing where 1 - 2^(1-k) DOES arise identically!"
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
        "description": (
            "At k=2, c=1, alpha=1/2 (nu=1/2), musta_Deff (1/2) 2 = 31/32 < 1 = c, "
            "violating c <= D_eff! No valid proof may imply musta_Deff (1/2) 2 >= 1."
        ),
        "specification": "example : (1 : Rat) ≤ musta_Deff (1 / 2) 2 := by\n  decide",
        "expected_outcome": "must_fail_to_certify",
    },
    {
        "control_id": "CTRL_NEG_FALSE_K1_ALPHA_QUARTER",
        "name": "False stability claim at k=1 (FORCE), alpha=1/4, c=1/100",
        "role": "negative_counterexample",
        "description": (
            "At k=1, c=1/100, alpha=1/4, c * musta_Deff (1/400) 1 > 2 > 1, "
            "violating c * D_eff <= 1! No valid proof may imply (1/100) * musta_Deff (1/400) 1 <= 1."
        ),
        "specification": "example : (1 / 100 : Rat) * musta_Deff (1 / 400) 1 ≤ 1 := by\n  decide",
        "expected_outcome": "must_fail_to_certify",
    },
]

PRIOR_ART = {
    "goal": GOAL,
    "entries": [
        {
            "identifier": "Toro2006_ANM56_1464",
            "title": "MUSTA: A multi-stage numerical flux (E. F. Toro, Appl. Numer. Math. 56, 2006)",
            "key_result": (
                "2-cell MUSTA-FORCE for linear advection reduces to S(l+1) = S(l) - nu*D(l), "
                "D(l+1) = r(nu)*D(l) with r(nu) = (1 - nu^2)/2, D0(nu) = (nu + 1/nu)/2."
            ),
            "known_obstruction": (
                "Von Neumann stability |G(theta)| <= 1 for all theta <=> c <= D_eff <= 1/c. "
                "For nu = alpha*c as c->0+, c*D_eff -> 1/(alpha * 2^k) (requiring alpha >= 2^(-k)), "
                "while at alpha=1, c->0+, G(pi) = 1 - 2*c*D_eff -> 1 - 2^(1-k)."
            ),
            "verified_source": True,
        },
        {
            "identifier": "ToroHidalgoDumbser2009_JCP228",
            "title": "FORCE schemes on unstructured meshes I (Toro, Hidalgo, Dumbser, JCP 2009)",
            "key_result": (
                "FORCE-alpha replaces dt by alpha*dt in LF and Richtmyer terms: "
                "for k=1, c^2 <= (2*alpha - 1)/alpha^2, so alpha <= 1/2 is unconditionally unstable."
            ),
            "verified_source": True,
        },
    ],
    "canonical_definitions": [
        "Pure core Lean 4.36.0 ONLY (NO `import Mathlib`). Use `Rat`, `Int`, `Nat` with `simp`, `rw`, `omega`, `decide`, induction.",
        "Von Neumann stability for 3-point linear advection flux with dissipation D and global CFL c > 0: c <= D ∧ c * D <= 1.",
    ],
    "known_barriers": [
        "NEVER use `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, or `native_decide`.",
        "The LOCKED FORMAL SPECIFICATION (`musta_D0`, `musta_r`, `musta_state`, `musta_Deff`) MUST appear verbatim in your .lean file.",
    ],
}

SEEDS = [
    {
        "seed_id": "E1_CLOSED_FORM_INDUCTION",
        "strategy": (
            "Prove by induction on `n : Nat` in pure core Lean 4.36.0 (Rat, no Mathlib, no sorry) "
            "the EXACT closed-form formula for `musta_state nu n` and `musta_Deff nu (n + 1)` "
            "for all `n : Nat` and `nu : Rat` with `nu ≠ 0` (expressing `-S(n)` and `D(n)` in terms of "
            "`(musta_r nu) ^ n` via `(1 - musta_r nu) * (-S(n)) = nu * (1 - (musta_r nu) ^ n)` and "
            "`D(n) = (musta_r nu) ^ n`!), AND deduce the exact closed-form identity for `musta_Deff`!"
        ),
    },
    {
        "seed_id": "E2_SIDEWAYS_DUAL_AND_GPI",
        "strategy": (
            "Investigate BOTH sideways exact origins of `1 - 2^(1 - k)` and prove them in pure core Lean 4.36.0 "
            "(Rat, no Mathlib, no sorry, preserving the locked spec verbatim):\n"
            "1. For the LF-biased recursive FORCE family `D_rec (alpha c : Rat) (k : Nat) := "
            "(1 - (1/2)^(k-1)) / (alpha * c) + (1/2)^(k-1) * (alpha * c)`, prove that the small-c "
            "leading coefficient `c * D_rec` is `(1 - (1/2)^(k-1)) / alpha`, so `<= 1` iff `alpha >= 1 - (1/2)^(k-1)`!\n"
            "2. For canonical 2-cell MUSTA-FORCE at `alpha = 1`, prove that the exact `c -> 0+` leading term "
            "of `G(pi) = 1 - 2 * c * musta_Deff` equals `1 - (1/2)^(k-1)` for all `k >= 1`!"
        ),
    },
    {
        "seed_id": "E3_COUNTEREXAMPLE_AND_STABILITY",
        "strategy": (
            "Formally prove in pure core Lean 4.36.0 (Rat, no Mathlib, no sorry, preserving the locked spec verbatim) "
            "BOTH:\n"
            "1. Concrete exact rational refutation of `alpha = 1 - 2^(1-k)` as a universal stability bound for "
            "canonical 2-cell MUSTA-FORCE: prove `musta_Deff (1/2) 2 < 1` (unstable at k=2, alpha=1/2, c=1) AND "
            "`musta_Deff (3/4) 3 < 1` (unstable at k=3, alpha=3/4, c=1) AND for small c (`c = 1/100`), "
            "`alpha = 1/4 < 3/4` IS stable at k=3 (`1/100 <= musta_Deff (1/400) 3` and `(1/100) * musta_Deff (1/400) 3 <= 1`)!\n"
            "2. General-k stability theorem for standard `alpha = 1` 2-cell MUSTA-FORCE: prove for ALL `k : Nat` "
            "(`k >= 1`) and ALL `c : Rat` with `0 < c ∧ c ≤ 1` that `c ≤ musta_Deff c k ∧ c * musta_Deff c k ≤ 1`!"
        ),
    },
]

# Fetch Pydantic schemas and failure modes from venv bridge
meta = bridge("schemas", {})
EXPLORER_SCHEMA = meta["ExplorerReport"]
VERDICT_SCHEMA = meta["FailureModeVerdict"]
BLANK_SLATE_SCHEMA = meta["BlankSlateResult"]
FAILURE_MODES = meta["failure_modes"]

run_id = args.get("run_id", "musta-force-live-01")
run_root = PROJECT_ROOT / "runs_workflow"
ledger_root = str((run_root / "ledger").resolve())
work_root = (run_root / "work" / run_id).resolve()
work_root.mkdir(parents=True, exist_ok=True)

phase("Stage 1: Parallel Distant-Seed Explorers (Lean 4.36.0)")
log(f"Launching {len(SEEDS)} parallel Explorers into isolated workspaces under {work_root}")


async def run_explorer_seed(seed: dict):
    ws = work_root / f"explorer_{seed['seed_id']}"
    ws.mkdir(parents=True, exist_ok=True)
    p = bridge(
        "explorer_prompt",
        {
            "ledger_root": ledger_root,
            "run_id": run_id,
            "goal": GOAL,
            "locked_spec": LOCKED_LEAN_SPEC,
            "seed_id": seed["seed_id"],
            "seed_strategy": seed["strategy"],
            "controls": SHARED_CONTROLS,
            "prior_art": PRIOR_ART,
        },
    )
    full_prompt = (
        f"WORKSPACE DIRECTORY (write ALL files ONLY here): {ws}\n"
        f"LEAN 4 COMPILER PATH: {LEAN_BIN}\n"
        f"CRITICAL LEAN 4.36.0 RULES:\n"
        f"- Pure core Lean 4.36.0 ONLY (NO `import Mathlib`).\n"
        f"- Include the LOCKED FORMAL SPECIFICATION verbatim in `{ws}/proof.lean`.\n"
        f"- Run `{LEAN_BIN} {ws}/proof.lean` via run_command and verify exit code 0, "
        f"zero `sorry`, and standard axioms only BEFORE calling `finish`.\n"
        f"- In your ExplorerReport JSON, list relative filename `[\"proof.lean\"]` in `artifact_files`.\n\n"
        + p["system"]
        + "\n\n"
        + p["prompt"]
    )
    raw = await agent(
        full_prompt,
        schema=EXPLORER_SCHEMA,
        role=f"Explorer {seed['seed_id']}",
        type_name="lean_prover_worker",
        model="inherit",
    )
    saved = bridge(
        "record_explorer",
        {"ledger_root": ledger_root, "run_id": run_id, "report": raw},
    )
    log(
        f"[{seed['seed_id']}] status={saved['status']} | "
        f"first_unjustified={saved['first_unjustified_step'][:100]} | "
        f"sideways={len(saved.get('sideways_discoveries', []))}"
    )
    return seed, ws, saved


explorer_outputs = await parallel(SEEDS, run_explorer_seed)

candidates = []
for seed, ws, rep in explorer_outputs:
    if rep.get("status") == "survived_exploration" and rep.get("candidate_claim"):
        candidates.append((rep["candidate_claim"], ws, LOCKED_LEAN_SPEC))
    for sw in rep.get("sideways_discoveries", []):
        sw_claim = dict(sw["claim"])
        sw_claim["origin"] = "sideways_dual"
        candidates.append((sw_claim, ws, LOCKED_LEAN_SPEC))

log(f"Collected {len(candidates)} candidate claim(s) for Gate 1 Deterministic Lean 4 Oracle.")

saturation_history = []
irreducible_uncertainties = []

for idx, (claim, ws, spec_lock) in enumerate(candidates, start=1):
    cid = claim["claim_id"]
    phase(f"Gate 1 (Lean 4.36 + leanchecker Oracle): {cid}")
    oracle_report = bridge(
        "verify_lean",
        {
            "claim": claim,
            "workspace": str(ws),
            "locked_spec": spec_lock,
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

    lean_files = [
        rel for rel in claim.get("artifact_files", []) if (ws / rel).is_file()
    ] or [p.name for p in sorted(ws.glob("*.lean"))]
    artifact_contents = {
        rel: (ws / rel).read_text(encoding="utf-8", errors="replace")
        for rel in lean_files
    }

    phase(f"Gate 2 (5 Blind Read-Only Failure-Mode Snipers): {cid}")

    async def run_sniper(mode: dict):
        rp = bridge(
            "reviewer_prompt",
            {
                "claim": claim,
                "locked_spec": spec_lock,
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
            "locked_spec": spec_lock,
            "controls": SHARED_CONTROLS,
        },
    )
    bs_prompt = (
        f"WORKSPACE DIRECTORY (brand new empty dir; write `repro.lean` ONLY here): {bs_ws}\n"
        f"LEAN 4 COMPILER PATH: {LEAN_BIN}\n"
        f"CRITICAL: Pure core Lean 4.36.0 ONLY (NO `import Mathlib`). Include the LOCKED CONTEXT SPEC "
        f"verbatim in `{bs_ws}/repro.lean`, prove the formal statement independently from scratch, "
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
            "locked_spec": spec_lock,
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

phase("Stage 5: Compile Human Expert Handover Dossier")
out = bridge(
    "compile_handover",
    {
        "ledger_root": ledger_root,
        "run_id": run_id,
        "goal": GOAL,
        "saturation_history": saturation_history,
        "irreducible_uncertainties": irreducible_uncertainties,
        "token_usage_summary": {"mode": "Antigravity run_workflow (subscription)"},
    },
)
log(f"Saved Handover Dossier to: {out['md_path']}")
print(out["markdown_report"])
