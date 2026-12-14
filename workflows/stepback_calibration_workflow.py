"""Live Step-Back-a-Generation Calibration Workflow on Antigravity Subscription.

Measures true swarm architectural efficiency on a weaker model tier (`flash_lite`)
across the 4 intermediate/hard pure core Lean 4.36.0 ladder problems (`L3`–`L6`)
with paired repeats (`R` repeats per task), comparing:
  1. `flash_lite::naive_pass_at_2::cold`  — 2 independent single-shot attempts + Lean 4.36 Oracle
  2. `flash_lite::alpoge_swarm::cold`     — 2 distant seeds + controls + Lean 4.36 Oracle + blind snipers + Blank Slater
  3. `flash_lite::alpoge_swarm::warm`     — same Alpöge swarm + CertifiedMemoryBank seeded with Lean-verified Tier-1 lemmas (`L1`, `L2`)

Produces `BENCHMARK_REPORT.md` and `BENCHMARK_REPORT.json` with:
  - Solve rate, mean wall time, per-task matrix
  - Failure-regime roofline breakdown
  - Paired McNemar exact p-values and zero-regression checks
"""

import json
import shutil
import subprocess
import time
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


bench_id = args.get("bench_id", "stepback-flash-lite-01")
weak_model = args.get("model_tier", "flash_lite")
repeats = int(args.get("repeats", 2))
k_attempts = int(args.get("k_attempts", 2))

out_dir = (PROJECT_ROOT / "runs_workflow" / "benchmarks" / bench_id).resolve()
out_dir.mkdir(parents=True, exist_ok=True)
bench_db = str(out_dir / "benchmark_trials.sqlite3")
bank_db = str(out_dir / "certified_memory_bank.sqlite3")

meta = bridge("schemas", {})
EXPLORER_SCHEMA = meta["ExplorerReport"]
VERDICT_SCHEMA = meta["FailureModeVerdict"]
BLANK_SLATE_SCHEMA = meta["BlankSlateResult"]
# Use 3 high-leverage failure-mode snipers (Spec Fidelity, Vacuity/Totalization, Axiom Hygiene)
SNIPER_MODES = [
    m
    for m in meta["failure_modes"]
    if m["mode_id"] in ("FM1_SPEC_FIDELITY", "FM3_VACUITY_AND_TOTALIZATION", "FM5_AXIOM_AND_KERNEL_HYGIENE")
]

phase("Stage 0: Seed CertifiedMemoryBank with Lean-Verified Tier-1 Lemmas (L1, L2)")
seed_res = bridge(
    "seed_memory_bank",
    {
        "bank_db": bank_db,
        "seed_work_dir": str(out_dir / "seed_work"),
        "require_lean_verification": True,
    },
)
log(f"Seeded CertifiedMemoryBank: admitted={seed_res['admitted']}, counts={seed_res['counts']}")

# Evaluate Tier 2 & Tier 3 capability-cliff tasks (L3, L4, L5, L6)
tasks = bridge("ladder_tasks", {"min_tier": 2})["tasks"]
log(f"Loaded {len(tasks)} calibration tasks (Tier 2-3): {[t['task_id'] for t in tasks]}")

DISTANT_SEEDS = [
    {
        "seed_id": "S1_DIRECT_ALGEBRA_INDUCTION",
        "strategy": (
            "Attack directly via core Lean 4.36.0 induction / algebraic expansion (`rw`, `omega`, "
            "`Int.sub_mul`, `Int.mul_sub`, `Int.mul_comm`, `Nat.pow_succ`). Avoid Mathlib tactics."
        ),
    },
    {
        "seed_id": "S2_HELPER_DECOMPOSITION",
        "strategy": (
            "Decompose into 1-2 clean private helper lemmas first (e.g., square non-negativity, "
            "auxiliary inequality `2*n+1 <= n*n`, or algebraic identity), then close the main theorem."
        ),
    },
]


async def run_naive_baseline_trial(task: dict, repeat_idx: int):
    tid = task["task_id"]
    t0 = time.monotonic()
    certified = False
    last_oracle = None
    receipt = ""
    worker_calls = 0

    for attempt in range(k_attempts):
        ws = out_dir / "work" / f"naive_{weak_model}_{tid}_r{repeat_idx}_a{attempt}"
        ws.mkdir(parents=True, exist_ok=True)
        prompt = (
            f"WORKSPACE DIRECTORY (write ONLY here): {ws}\n"
            f"LEAN 4 COMPILER: {LEAN_BIN}\n"
            f"Write `{ws}/proof.lean` in PURE CORE Lean 4.36.0 (NO `import Mathlib`, NO `sorry`, NO `axiom`, NO `native_decide`).\n"
            f"Include the LOCKED SPEC verbatim, verify with `{LEAN_BIN} {ws}/proof.lean`, then call `finish` with ExplorerReport JSON (`artifact_files: [\"proof.lean\"]`).\n\n"
            f"GOAL:\n{task['goal']}\n\n"
            f"LOCKED SPEC (VERBATIM):\n```lean\n{task['locked_spec']}\n```\n"
        )
        try:
            await agent(
                prompt,
                schema=EXPLORER_SCHEMA,
                role=f"Naive {tid} r{repeat_idx} a{attempt}",
                type_name="lean_prover_worker",
                model=weak_model,
            )
            worker_calls += 1
        except Exception as exc:
            log(f"[naive {tid} r{repeat_idx} a{attempt}] worker error: {exc}")
            continue

        claim = {
            "claim_id": f"{tid}_naive_r{repeat_idx}_a{attempt}",
            "title": task["title"],
            "formal_statement": task["locked_spec"],
            "informal_statement": task["goal"],
            "artifact_files": ["proof.lean"],
        }
        oracle = bridge(
            "verify_lean",
            {
                "claim": claim,
                "workspace": str(ws),
                "locked_spec": task["locked_spec"],
                "controls": task["controls"],
                "require_independent_checker": False,
            },
        )
        last_oracle = oracle
        if oracle["passed"]:
            certified = True
            receipt = oracle["receipt_hash"]
            break

    wall = round(time.monotonic() - t0, 2)
    trial = bridge(
        "record_trial",
        {
            "bench_db": bench_db,
            "task_id": tid,
            "tier": task["tier"],
            "repeat_idx": repeat_idx,
            "model_tier": weak_model,
            "harness_name": f"naive_pass_at_{k_attempts}",
            "memory_mode": "cold",
            "certified": certified,
            "oracle_passed": last_oracle["passed"] if last_oracle else None,
            "controls_separated": last_oracle["controls_separated"] if last_oracle else None,
            "spec_integrity_ok": last_oracle["spec_integrity_ok"] if last_oracle else None,
            "forbidden_constructs": last_oracle["forbidden_constructs"] if last_oracle else None,
            "worker_calls": worker_calls,
            "wall_seconds": wall,
            "oracle_receipt_hash": receipt,
        },
    )
    log(f"[naive_pass_at_{k_attempts} cold] {tid} r{repeat_idx}: certified={certified} regime={trial['regime']} ({wall}s)")
    return trial


async def run_alpoge_swarm_trial(task: dict, repeat_idx: int, warm_memory: bool):
    tid = task["task_id"]
    mem_mode = "warm" if warm_memory else "cold"
    t0 = time.monotonic()
    run_id = f"alpoge_{mem_mode}_{weak_model}_{tid}_r{repeat_idx}"
    ledger_root = str(out_dir / "ledgers")
    worker_calls = 0

    prior_art = None
    if warm_memory:
        prior_art = bridge(
            "retrieve_memory",
            {
                "bank_db": bank_db,
                "goal": f"{task['goal']}\n{task['locked_spec']}",
                "tags": task["tags"],
                "max_entries": 3,
            },
        )

    # Stage 1: Parallel distant seeds
    async def run_seed(seed: dict):
        ws = out_dir / "work" / f"{run_id}_{seed['seed_id']}"
        ws.mkdir(parents=True, exist_ok=True)
        p = bridge(
            "explorer_prompt",
            {
                "ledger_root": ledger_root,
                "run_id": run_id,
                "goal": task["goal"],
                "locked_spec": task["locked_spec"],
                "seed_id": seed["seed_id"],
                "seed_strategy": seed["strategy"],
                "controls": task["controls"],
                "prior_art": prior_art,
            },
        )
        full_prompt = (
            f"WORKSPACE DIRECTORY (write ONLY here): {ws}\n"
            f"LEAN 4 COMPILER: {LEAN_BIN}\n"
            f"PURE CORE Lean 4.36.0 ONLY (NO `import Mathlib`, NO `sorry`, NO `axiom`, NO `native_decide`).\n"
            f"Include the LOCKED FORMAL SPECIFICATION verbatim in `{ws}/proof.lean`, verify with "
            f"`{LEAN_BIN} {ws}/proof.lean`, and if helpful reuse any certified lemmas from the Prior Art Dossier.\n"
            f"Set `artifact_files: [\"proof.lean\"]` in your ExplorerReport JSON.\n\n"
            + p["system"]
            + "\n\n"
            + p["prompt"]
        )
        try:
            raw = await agent(
                full_prompt,
                schema=EXPLORER_SCHEMA,
                role=f"Alpoge-{mem_mode} {tid} r{repeat_idx} {seed['seed_id']}",
                type_name="lean_prover_worker",
                model=weak_model,
            )
            return seed, ws, raw
        except Exception as exc:
            log(f"[alpoge {mem_mode} {tid} r{repeat_idx} {seed['seed_id']}] worker error: {exc}")
            return seed, ws, {"status": "stalled", "first_unjustified_step": f"worker_error: {exc}"}

    seed_results = await parallel(DISTANT_SEEDS[:k_attempts], run_seed)
    worker_calls += len(seed_results)

    certified = False
    receipt = ""
    last_oracle = None
    critic_fatals = 0
    bs_passed = None
    explorer_statuses = [r.get("status", "") for _, _, r in seed_results]

    for seed, ws, rep in seed_results:
        claim = rep.get("candidate_claim") or {
            "claim_id": f"{tid}_{seed['seed_id']}",
            "title": task["title"],
            "formal_statement": task["locked_spec"],
            "informal_statement": task["goal"],
            "artifact_files": ["proof.lean"],
        }
        claim["artifact_files"] = ["proof.lean"]
        if not (ws / "proof.lean").is_file():
            continue

        # Gate 1: Deterministic Lean 4.36.0 + Negative Controls
        oracle = bridge(
            "verify_lean",
            {
                "claim": claim,
                "workspace": str(ws),
                "locked_spec": task["locked_spec"],
                "controls": task["controls"],
                "require_independent_checker": False,
            },
        )
        last_oracle = oracle
        if not oracle["passed"]:
            continue

        # Gate 2: Blind Read-Only Failure-Mode Snipers
        artifact_contents = {"proof.lean": (ws / "proof.lean").read_text(encoding="utf-8", errors="replace")}

        async def run_sniper(mode: dict):
            rp = bridge(
                "reviewer_prompt",
                {
                    "claim": claim,
                    "locked_spec": task["locked_spec"],
                    "artifact_contents": artifact_contents,
                    "oracle_report": oracle,
                    "controls": task["controls"],
                    "mode": mode,
                    "reviewer_pass": 1,
                },
            )
            try:
                return await agent(
                    rp["system"] + "\n\n" + rp["prompt"],
                    schema=VERDICT_SCHEMA,
                    role=f"Blind {mode['mode_id']} ({tid} r{repeat_idx})",
                    type_name="blind_sniper_reviewer",
                    model=weak_model,
                )
            except Exception as exc:
                return {
                    "mode_id": mode["mode_id"],
                    "reviewer_pass": 1,
                    "decision": "UNCERTAIN_NEEDS_HUMAN",
                    "objections": [],
                    "residual_uncertainty": f"worker_error: {exc}",
                }

        verdicts = await parallel(SNIPER_MODES, run_sniper)
        worker_calls += len(verdicts)
        fatals = [
            obj
            for v in verdicts
            for obj in v.get("objections", [])
            if obj.get("severity") in ("fatal", "major")
        ]
        critic_fatals += len(fatals)
        if fatals:
            continue

        # Gate 3: Statement-Only Blank-Slate Re-derivation (fresh empty dir!)
        bs_ws = out_dir / "work" / f"{run_id}_blank_slate"
        bs_ws.mkdir(parents=True, exist_ok=True)
        bp = bridge(
            "blank_slater_prompt",
            {
                "ledger_root": ledger_root,
                "run_id": run_id,
                "claim": claim,
                "locked_spec": task["locked_spec"],
                "controls": task["controls"],
            },
        )
        # Note: in warm mode, certified memory lemmas are also legitimate certified dependencies!
        warm_hint = ""
        if warm_memory and prior_art and prior_art.get("canonical_definitions"):
            warm_hint = (
                "\nCERTIFIED MEMORY BANK LEMMAS YOU MAY REUSE:\n"
                + "\n\n".join(prior_art["canonical_definitions"])
                + "\n"
            )
        bs_prompt = (
            f"WORKSPACE DIRECTORY (empty dir; write `repro.lean` ONLY here): {bs_ws}\n"
            f"LEAN 4 COMPILER: {LEAN_BIN}\n"
            f"PURE CORE Lean 4.36.0 ONLY (NO `import Mathlib`, NO `sorry`). Include LOCKED CONTEXT SPEC "
            f"verbatim in `{bs_ws}/repro.lean` and compile with `{LEAN_BIN} {bs_ws}/repro.lean`.\n"
            + warm_hint
            + "\n"
            + bp["system"]
            + "\n\n"
            + bp["prompt"]
        )
        try:
            bs_raw = await agent(
                bs_prompt,
                schema=BLANK_SLATE_SCHEMA,
                role=f"Blank Slater ({mem_mode} {tid} r{repeat_idx})",
                type_name="lean_prover_worker",
                model=weak_model,
            )
        except Exception as exc:
            log(f"[blank_slater {mem_mode} {tid} r{repeat_idx}] worker error: {exc}")
            bs_raw = {"claim_id": claim["claim_id"], "succeeded": False}
        worker_calls += 1
        repro_files = [str(p.relative_to(bs_ws)) for p in sorted(bs_ws.glob("*.lean"))]
        repro_claim = dict(claim)
        repro_claim["artifact_files"] = repro_files
        repro_oracle = bridge(
            "verify_lean",
            {
                "claim": repro_claim,
                "workspace": str(bs_ws),
                "locked_spec": task["locked_spec"],
                "controls": task["controls"],
                "require_independent_checker": False,
            },
        )
        bs_passed = bool(bs_raw.get("succeeded") and repro_oracle["passed"])
        if bs_passed:
            certified = True
            receipt = oracle["receipt_hash"]
            break

    wall = round(time.monotonic() - t0, 2)
    trial = bridge(
        "record_trial",
        {
            "bench_db": bench_db,
            "task_id": tid,
            "tier": task["tier"],
            "repeat_idx": repeat_idx,
            "model_tier": weak_model,
            "harness_name": "alpoge_swarm",
            "memory_mode": mem_mode,
            "certified": certified,
            "oracle_passed": last_oracle["passed"] if last_oracle else None,
            "controls_separated": last_oracle["controls_separated"] if last_oracle else None,
            "spec_integrity_ok": last_oracle["spec_integrity_ok"] if last_oracle else None,
            "forbidden_constructs": last_oracle["forbidden_constructs"] if last_oracle else None,
            "critic_fatal_count": critic_fatals,
            "blank_slate_passed": bs_passed,
            "explorer_statuses": explorer_statuses,
            "worker_calls": worker_calls,
            "wall_seconds": wall,
            "oracle_receipt_hash": receipt,
        },
    )
    log(f"[alpoge_swarm {mem_mode}] {tid} r{repeat_idx}: certified={certified} regime={trial['regime']} ({wall}s)")
    return trial


trial_pairs = [(t, r) for t in tasks for r in range(repeats)]

phase(f"Stage 1: Baseline naive_pass_at_{k_attempts} ({weak_model}, cold)")
await parallel(trial_pairs, lambda tr: run_naive_baseline_trial(tr[0], tr[1]))

phase(f"Stage 2: Alpoge Swarm COLD ({weak_model}, empty memory bank)")
await parallel(trial_pairs, lambda tr: run_alpoge_swarm_trial(tr[0], tr[1], False))

phase(f"Stage 3: Alpoge Swarm WARM ({weak_model} + CertifiedMemoryBank)")
await parallel(trial_pairs, lambda tr: run_alpoge_swarm_trial(tr[0], tr[1], True))

phase("Stage 4: Compile Statistical Iso-Token Calibration Report")
base_key = f"{weak_model}::naive_pass_at_{k_attempts}::cold"
cold_key = f"{weak_model}::alpoge_swarm::cold"
warm_key = f"{weak_model}::alpoge_swarm::warm"

report = bridge(
    "compile_benchmark_report",
    {
        "bench_db": bench_db,
        "benchmark_name": bench_id,
        "out_dir": str(out_dir),
        "comparisons": [
            [base_key, cold_key],
            [base_key, warm_key],
            [cold_key, warm_key],
        ],
    },
)
log(f"Saved calibration report to {report['md_path']}")
print(report["markdown_report"])
