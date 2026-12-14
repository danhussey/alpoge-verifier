# Step-Back Swarm Calibration Report: `stepback-flash-lite-01`

## 1. Harness Summary (Solve Rate, Compute & Wall Time)

| Model | Harness | Memory | Solved / Total | Solve Rate | Tasks (>=1) | Mean Wall (s) | Tokens / Solve |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| `flash_lite` | `alpoge_swarm` | `cold` | 3/8 | **37.5%** | 2/4 | 712.5s | N/A |
| `flash_lite` | `alpoge_swarm` | `warm` | 5/8 | **62.5%** | 3/4 | 825.3s | N/A |
| `flash_lite` | `naive_pass_at_2` | `cold` | 8/8 | **100.0%** | 4/4 | 123.1s | N/A |

## 2. Failure-Regime Roofline Breakdown

- **`flash_lite::alpoge_swarm::cold`:** `blank_slate_failed`=4, `solved`=3, `spec_drift`=1
- **`flash_lite::alpoge_swarm::warm`:** `exploration_starved`=1, `solved`=5, `spec_drift`=2
- **`flash_lite::naive_pass_at_2::cold`:** `solved`=8

## 3. Paired Lift & Regression Analysis

- **`flash_lite::alpoge_swarm::cold` vs `flash_lite::naive_pass_at_2::cold`** (n=8 paired trials): lift=**-62.5%** (candidate-only wins=0, regressions=5, McNemar exact p=0.0625) — regressed tasks: `['L4_CAUCHY_SCHWARZ_2D_INT', 'L5_N_SQ_LE_POW2', 'L6_CYCLIC_THREE_VAR_INT']`
- **`flash_lite::alpoge_swarm::warm` vs `flash_lite::naive_pass_at_2::cold`** (n=8 paired trials): lift=**-37.5%** (candidate-only wins=0, regressions=3, McNemar exact p=0.2500) — regressed tasks: `['L4_CAUCHY_SCHWARZ_2D_INT', 'L5_N_SQ_LE_POW2']`
- **`flash_lite::alpoge_swarm::warm` vs `flash_lite::alpoge_swarm::cold`** (n=8 paired trials): lift=**+25.0%** (candidate-only wins=2, regressions=0, McNemar exact p=0.5000) — zero task regressions

## 4. Per-Task Solve Matrix

| Task | `flash_lite::alpoge_swarm::cold` | `flash_lite::alpoge_swarm::warm` | `flash_lite::naive_pass_at_2::cold` |
| :--- | :---: | :---: | :---: |
| `L3_SUM_FIRST_N` | 2/2 | 2/2 | 2/2 |
| `L4_CAUCHY_SCHWARZ_2D_INT` | 0/2 (blank_slate_failed) | 0/2 (spec_drift) | 2/2 |
| `L5_N_SQ_LE_POW2` | 1/2 (spec_drift) | 1/2 (exploration_starved) | 2/2 |
| `L6_CYCLIC_THREE_VAR_INT` | 0/2 (blank_slate_failed) | 2/2 | 2/2 |
