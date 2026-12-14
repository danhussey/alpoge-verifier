"""Live Lean 4 + Google Antigravity SDK template.

Prerequisites:
  1. Install Lean 4 via elan: https://lean-lang.org/install/
  2. Install dependencies: `uv sync`
  3. Set GEMINI_API_KEY (from https://aistudio.google.com/app/api-keys)
     OR pass `litert_model_path` to AntigravitySDKBackend for local execution.
"""

from __future__ import annotations

import asyncio
from pathlib import Path

from alpoge_verifier import (
    AntigravitySDKBackend,
    ControlObject,
    EpistemicKernel,
    KernelConfig,
)
from alpoge_verifier.plugins import FormalMathPlugin
from alpoge_verifier.schemas import ControlRole

LOCKED_LEAN_SPEC = """
theorem two_mul_le_sq_add_sq (a b : Int) : 2 * a * b ≤ a * a + b * b :=
"""

SHARED_LEAN_CONTROLS = [
    ControlObject(
        control_id="CTRL_NEG_STRICT_3AB",
        name="False strengthened inequality 3ab <= a^2 + b^2",
        role=ControlRole.NEGATIVE_COUNTEREXAMPLE,
        description=(
            "False at a=1, b=1 (3 <= 2 is false). If the candidate file introduces "
            "inconsistent axioms or lemmas that make this compile cleanly, the branch is killed."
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
    root = Path("./runs_lean4")
    plugin = FormalMathPlugin()
    backend = AntigravitySDKBackend(
        # Reads GEMINI_API_KEY from environment by default.
        # Optionally set `reviewer_model` or `litert_model_path` for cross-family reviewers.
        app_data_dir=(root / "antigravity_data").resolve(),
    )
    kernel = EpistemicKernel(
        plugin=plugin,
        backend=backend,
        config=KernelConfig(
            ledger_root=root / "ledger",
            work_root=root / "work",
            max_revision_cycles=2,
            max_review_passes=4,
            zero_novelty_streak_to_stop=2,
            require_blank_slate_repro=True,
        ),
    )
    dossier = await kernel.run(
        goal=(
            "Prove `two_mul_le_sq_add_sq` in Lean 4 without Mathlib or `sorry`, "
            "using only standard Lean axioms, while respecting all shared controls."
        ),
        locked_spec=LOCKED_LEAN_SPEC,
        controls=SHARED_LEAN_CONTROLS,
    )
    print(dossier.markdown_report)


if __name__ == "__main__":
    asyncio.run(main())
