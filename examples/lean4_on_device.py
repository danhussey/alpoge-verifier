"""100% On-Device Lean 4 + Google Antigravity SDK example (zero API key required).

Designed for 16 GB Apple Silicon Macs:
  - Uses `max_concurrent_workers=1` so only one local model instance occupies
    unified Metal GPU memory at a time (preventing OOM across parallel seeds/reviewers
    while keeping 100% isolated ephemeral context windows).
  - Supports either:
      1. Managed LiteRT (`AntigravitySDKBackend.litert(...)` — e.g. Gemma 4 E4B ~3.65 GB)
      2. External Ollama/LM Studio (`AntigravitySDKBackend.local_openai(...)` — keeps
         model weights hot in RAM across ephemeral worker resets!)
"""

from __future__ import annotations

import asyncio
import os
from pathlib import Path

from alpoge_verifier import (
    AntigravitySDKBackend,
    ControlObject,
    EpistemicKernel,
    KernelConfig,
)
from alpoge_verifier.plugins import FormalMathPlugin
from alpoge_verifier.runner import WorkerBudget
from alpoge_verifier.schemas import ControlRole, PriorArtDossier

LOCKED_LEAN_SPEC = "theorem two_mul_le_sq_add_sq (a b : Int) : 2 * a * b ≤ a * a + b * b :="

SHARED_LEAN_CONTROLS = [
    ControlObject(
        control_id="CTRL_NEG_STRICT_3AB",
        name="False strengthened inequality 3ab <= a^2 + b^2",
        role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
        description=(
            "False at a=1, b=1 (3 <= 2 is false). If the candidate introduces "
            "inconsistent axioms or lemmas that make this compile cleanly, it is auto-killed."
        ),
        specification=(
            "example (a b : Int) : 3 * a * b ≤ a * a + b * b := by\n"
            "  have h := two_mul_le_sq_add_sq a b\n"
            "  omega"
        ),
        expected_outcome="must_fail_to_certify",
    ),
]


async def main() -> None:
    root = Path("./runs_lean4_on_device").resolve()
    model_path = os.environ.get(
        "LITERT_MODEL_PATH",
        "~/.litert-lm/models/gemma4-e4b/model.litertlm",
    )

    if os.environ.get("USE_LOCAL_OPENAI") == "1":
        backend = AntigravitySDKBackend.local_openai(
            model=os.environ.get("LOCAL_OPENAI_MODEL", "gemma4:e4b"),
            base_url=os.environ.get("LOCAL_OPENAI_BASE_URL", "http://localhost:11434/v1"),
            app_data_dir=root / "antigravity_data",
        )
    else:
        backend = AntigravitySDKBackend.litert(
            model_path=model_path,
            backend="gpu",  # Apple Silicon Metal
            cache_dir=root / "litert_metal_cache",
            enable_speculative_decoding=True,
            app_data_dir=root / "antigravity_data",
        )

    plugin = FormalMathPlugin(
        preset_prior_art=PriorArtDossier(
            goal="Prove 2ab <= a^2 + b^2 in core Lean 4 (no Mathlib, no sorry).",
            canonical_definitions=[
                "Core Lean 4 `Int` arithmetic and `omega` / `Int.mul_self_nonneg`."
            ],
            known_barriers=[
                "Avoid `sorry`, `admit`, `axiom`, `native_decide`, or weakening the signature."
            ],
        )
    )

    # Compact budgets tailored for on-device 64k KV-cache LiteRT models
    local_budget = WorkerBudget(
        max_model_calls=8,
        max_tool_calls=20,
        max_input_tokens=36_000,
        max_output_tokens=6_000,
        max_total_tokens=42_000,
        compaction_threshold=32_000,
    )

    kernel = EpistemicKernel(
        plugin=plugin,
        backend=backend,
        config=KernelConfig(
            ledger_root=root / "ledger",
            work_root=root / "work",
            max_revision_cycles=1,
            max_review_passes=2,
            zero_novelty_streak_to_stop=1,
            require_blank_slate_repro=True,
            max_concurrent_workers=1,  # 16 GB Mac safe: one local model active at a time
            explorer_budget=local_budget,
            reviewer_budget=local_budget,
            blank_slater_budget=local_budget,
        ),
    )

    dossier = await kernel.run(
        goal=(
            "Write `proof.lean` proving `two_mul_le_sq_add_sq` in Lean 4 using only "
            "standard axioms (zero `sorry`). Run `lean proof.lean` to verify before reporting."
        ),
        locked_spec=LOCKED_LEAN_SPEC,
        controls=SHARED_LEAN_CONTROLS,
    )
    print(dossier.markdown_report)


if __name__ == "__main__":
    asyncio.run(main())
