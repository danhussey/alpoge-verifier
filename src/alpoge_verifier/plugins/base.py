"""DomainPlugin protocol: pluggable verifiability layer across science domains.

Every highly verifiable science domain (Maths/Lean, Formal CS/Z3, Elec/Verilator+SPICE,
CompBio/CompOnc/CompNeuroPsych sealed-holdout+null controls) plugs into the exact
same EpistemicKernel by implementing this interface.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

from ..runner import AgentBackend
from ..schemas import (
    ClaimSpec,
    ControlObject,
    FailureModeSpec,
    OracleReport,
    PriorArtDossier,
)


@dataclass(frozen=True)
class ExplorationSeed:
    """One deliberately distant research angle assigned to a concurrent Explorer."""

    seed_id: str
    strategy: str


class DomainPlugin(Protocol):
    """Domain-specific oracle, controls, failure modes, and literature grounding."""

    name: str

    async def scout_literature(
        self,
        goal: str,
        backend: AgentBackend,
        work_dir: Path,
    ) -> PriorArtDossier: ...

    def distant_seeds(self, goal: str) -> list[ExplorationSeed]: ...

    def default_controls(self, goal: str) -> list[ControlObject]: ...

    def failure_modes(self) -> list[FailureModeSpec]: ...

    def sealed_path_substrings(self) -> list[str]: ...

    async def run_oracle(
        self,
        *,
        claim: ClaimSpec,
        workspace: Path,
        locked_spec: str,
        controls: list[ControlObject],
    ) -> OracleReport: ...
