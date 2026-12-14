# `alpoge-verifier`

An **Alpöge-style epistemic verification harness** for highly verifiable science domains, built on the **Google Antigravity Python SDK**.

## Core Epistemic Architecture (Alpöge B.6 Principles)

1. **Deterministic Kernel, Untrusted Ephemeral Workers** — Plain Python owns the Claim DAG, SQLite/JSONL ledger, and escalation gates. Every LLM worker is a fresh, short-lived Antigravity `Agent` with strict `BudgetConfig` ceilings so long-context degradation never silently corrupts verification.
2. **Epistemic Contract & Null-Result Parity** — Reporting `null_result`, `vacuous`, or `killed_by_control` is a first-class rewarded outcome. Every explorer must declare `first_unjustified_step`.
3. **Parallelism with Shared Control Objects** — Concurrent explorers run on deliberately distant seeds (`E1`–`E4`) against the exact same `ControlSuite`. Any method that over-certifies a negative counterexample control is **auto-killed** by the deterministic Oracle before any reviewer sees it.
4. **Route Around the Claimant** — Surviving candidates face a concurrent panel of **blind failure-mode sniper reviewers** (`FM1`–`FM5`) running under read-only Antigravity `policy` (`policy.deny_all()` + explicit read allowlist) with **zero access to the claimant's chain-of-thought or other reviewers**.
5. **Statement-Only Blank-Slate Re-derivation** — After the blind panel clears, a fresh Blank Slater receives *only* the formal statement + certified dependency cards (zero claimant proof/code) and must independently reprove it past the deterministic Oracle.
6. **Sideways Arrival Capture** — Vacuous or blocked lines can emit `sideways_discoveries` (e.g., non-vacuous duals); sideways claims go through the exact same Controls + Oracle + Blind Panel + Blank Slater gates before escalation.
7. **Saturation Detection & Human Handover** — `SaturationMonitor` tracks novel objections per independent review pass and halts cleanly with a Markdown + JSON `HumanHandoverDossier` listing machine receipts and irreducible uncertainties for a human expert.

## Plugin A: Maths & Formal CS (Included)

- **`Lean4Oracle`**: Comment-aware static hygiene (`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`), verbatim locked-spec check, `lean`/`lake` execution, strict `#print axioms` allowlist (`propext`, `Classical.choice`, `Quot.sound`), optional independent `leanchecker`/`lean4lean` check, and Lean control-object separation.
- **`Z3FormalCSOracle`**: Runs real Z3 SMT-LIB2 proofs (`unsat` of negated conjecture), automatic **premise-consistency `sat` check** (catches vacuous axioms!), verbatim locked-spec check, and negative control counterexample checks.

## Setup

```bash
# 1. Install Python dependencies (including google-antigravity + litert-lm)
uv sync --extra dev --extra on-device

# 2. Check local toolchain & hardware readiness
uv run alpoge-verify doctor
```

### On-Device Execution (Zero API Key Required)

On a **16 GB Apple Silicon Mac**, use `max_concurrent_workers=1` so only one local model occupies Metal unified memory at a time (while keeping every Explorer, Blind Reviewer, and Blank Slater in a 100% isolated ephemeral context window):

- **Option 1 — Managed LiteRT (`LiteRTAgentConfig`):**
  Import a 16 GB-friendly Gemma 4 checkpoint (e.g., **Gemma 4 E4B**, ~3.65 GB, with Multi-Token Prediction speculative decoding; note that 26B requires 24 GB+ RAM):
  ```bash
  uv run litert-lm import \
    --from-huggingface-repo=litert-community/gemma-4-E4B-it-litert-lm \
    gemma-4-E4B-it.litertlm \
    gemma4-e4b
  uv run python examples/lean4_on_device.py
  ```
- **Option 2 — Local Server (`LocalOpenAIAgentConfig`, e.g. Ollama / LM Studio):**
  Keeps weights hot in unified RAM across ephemeral worker resets:
  ```bash
  USE_LOCAL_OPENAI=1 LOCAL_OPENAI_MODEL=gemma4:e4b uv run python examples/lean4_on_device.py
  ```
- **Option 3 — Cloud (Optional):** Export `GEMINI_API_KEY` from [Google AI Studio](https://aistudio.google.com/app/api-keys) or configure Vertex AI (`vertex=True`).

## Running Tests, Demo & Archiving Runs

```bash
pytest
python3 examples/z3_bounded_invariant_demo.py

# Promote certified results to results/<label>/ and compress raw traces/SQLite/workdirs to traces/<label>-traces.tar.gz
uv run alpoge-verify archive <run_id> --label <archive-label>
```

### Repository Layout for Results & Traces

- `results/<run-label>/` — Final, human-readable **Handover Dossiers**, SHA-256 `MANIFEST.json`, **certified proofs**, and **independent Blank-Slate reproofs** (tracked in Git).
- `traces/<run-label>-traces.tar.gz` — Maximum-compression archives of raw SQLite ledgers, JSONL audit logs, and intermediate non-final workspaces.
- `runs_workflow/` (gitignored) — Ephemeral uncompressed scratch storage used during live runs.

## Swarm Scaling & Step-Back Calibration Lab

- **`CertifiedMemoryBank`** (`memory_bank.py`): Cross-run SQLite library enforcing a zero-poisoning admission gate (requires Oracle receipt + cleared blind snipers + Blank-Slate re-derivation) and a separate dead-end signature store, automatically retrieved into Stage 0 (`PriorArtDossier`).
- **`StepBackBenchmark`** (`benchmark.py`): Curated 6-problem pure core Lean 4.36.0 capability-cliff ladder (`L1`–`L6`) comparing iso-attempt `naive_pass_at_k` vs. Cold vs. Warm (`CertifiedMemoryBank`) Alpöge swarms across paired repeats.
- **Failure-Regime Telemetry** (`telemetry.py`): Classifies every failure (`exploration_starved`, `context_rotted`, `spec_drift`, `control_overcertified`, `oracle_logic_or_syntax_gap`, `critic_rejected`, `blank_slate_failed`) and computes exact two-sided McNemar p-values, paired lift, and regression checks.
