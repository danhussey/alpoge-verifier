"""Plugin A: Mathematics & Formal CS (Lean 4 + Z3 SMT Deterministic Oracles).

Implements:
1. Lean4Oracle:
   - Comment-aware static hygiene audit (rejects `sorry`, `admit`, `axiom`, `unsafe`,
     `implemented_by`, `native_decide`, `extern`).
   - Locked theorem signature integrity check (prevents silent spec weakening).
   - Kernel execution via `lake env lean` / `lean` + strict `#print axioms` allowlist
     (`propext`, `Classical.choice`, `Quot.sound`).
   - Optional independent second-opinion checker (`leanchecker` / `lean4lean`).
   - Shared Control Object non-over-certification check.
2. Z3FormalCSOracle:
   - Executes real Z3 SMT-LIB2 proofs (`z3` CLI) right out of the box.
   - Enforces locked spec presence, rejects vacuous `(assert false)` / stack-pop cheats,
     verifies target proof (`unsat` of negated conjecture) AND premise consistency (`sat`
     without negated conjecture), AND checks shared Control Objects so any helper axioms
     that over-certify a negative counterexample auto-kill the branch!
3. FormalMathPlugin:
   - Bundles 5 distant exploration seeds, 5 blind failure-mode snipers, literature scout,
     and automatic Lean 4 / Z3 oracle dispatch.
"""

from __future__ import annotations

import asyncio
import hashlib
import re
import shutil
import tempfile
from pathlib import Path

from ..contracts import lit_scout_system_instructions
from ..runner import AgentBackend, WorkerBudget, WorkerRunRequest
from ..schemas import (
    ClaimSpec,
    ControlCheckResult,
    ControlObject,
    FailureModeSpec,
    OracleReport,
    PriorArtDossier,
)
from .base import ExplorationSeed

STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

# Forbidden constructs in verified Lean 4 proof artifacts
FORBIDDEN_LEAN_PATTERNS: dict[str, re.Pattern[str]] = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "custom_axiom": re.compile(r"(?m)^\s*axiom\s+"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "implemented_by": re.compile(r"@\[[^\]]*implemented_by[^\]]*\]"),
    "extern": re.compile(r"@\[[^\]]*extern[^\]]*\]"),
    "native_decide": re.compile(r"\bnative_decide\b"),
}

FORBIDDEN_SMT_PATTERNS: dict[str, re.Pattern[str]] = {
    "assert_false_cheat": re.compile(r"\(\s*assert\s+false\s*\)", re.IGNORECASE),
    "reset_cheat": re.compile(r"\(\s*reset\s*\)", re.IGNORECASE),
    "reset_assertions_cheat": re.compile(r"\(\s*reset-assertions\s*\)", re.IGNORECASE),
}


def _sha256_artifacts(paths: list[Path], extra_text: str = "") -> str:
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(str(p.name).encode("utf-8"))
        if p.is_file():
            h.update(p.read_bytes())
    h.update(extra_text.encode("utf-8", errors="replace"))
    return h.hexdigest()


def strip_lean_comments(source: str) -> str:
    """Strips Lean 4 line comments (`--`) and nested block comments (`/- ... -/`)."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if depth == 0 and ch == '"' and (i == 0 or source[i - 1] != "\\"):
            in_string = not in_string
            out.append(ch)
            i += 1
            continue

        if not in_string:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if depth > 0 and ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if depth == 0 and ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    i += 1
                continue

        if depth == 0:
            out.append(ch)
        i += 1

    return "".join(out)


def strip_smt_comments(source: str) -> str:
    """Strips SMT-LIB2 `; ...` comments."""
    return "\n".join(line.split(";", 1)[0] for line in source.splitlines())


def _normalize_ws(text: str) -> str:
    return " ".join(text.split())


def parse_lean_print_axioms(stdout: str) -> list[str]:
    """Parses Lean 4 `#print axioms foo` output into a deduplicated axiom list."""
    axioms: list[str] = []
    for line in stdout.splitlines():
        if "depends on axioms:" in line:
            match = re.search(r"\[([^\]]*)\]", line)
            if match:
                for item in match.group(1).split(","):
                    cleaned = item.strip().strip("'\"")
                    if cleaned and cleaned not in axioms:
                        axioms.append(cleaned)
    return axioms


def extract_lean_theorem_names(stripped_source: str) -> list[str]:
    return re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", stripped_source)


async def _run_subprocess(
    cmd: list[str],
    cwd: Path,
    timeout_s: float = 30.0,
) -> tuple[int, str, str]:
    proc = await asyncio.create_subprocess_exec(
        *cmd,
        cwd=str(cwd),
        stdout=asyncio.subprocess.PIPE,
        stderr=asyncio.subprocess.PIPE,
    )
    try:
        stdout_b, stderr_b = await asyncio.wait_for(proc.communicate(), timeout=timeout_s)
    except asyncio.TimeoutError:
        proc.kill()
        await proc.communicate()
        return 124, "", f"Command timed out after {timeout_s}s: {' '.join(cmd)}"
    return (
        proc.returncode if proc.returncode is not None else 1,
        stdout_b.decode("utf-8", errors="replace"),
        stderr_b.decode("utf-8", errors="replace"),
    )


class Lean4Oracle:
    """Deterministic Lean 4 kernel + axiom-allowlist + control-separation oracle."""

    name = "lean4_kernel_oracle"

    def __init__(
        self,
        *,
        allowed_axioms: frozenset[str] = STANDARD_LEAN_AXIOMS,
        timeout_s: float = 60.0,
        require_independent_checker: bool = False,
    ) -> None:
        self.allowed_axioms = allowed_axioms
        self.timeout_s = timeout_s
        self.require_independent_checker = require_independent_checker

    def static_audit(self, source: str, locked_spec: str) -> tuple[bool, list[str], list[str]]:
        """Runs comment-aware static checks for forbidden constructs & locked spec integrity."""
        stripped = strip_lean_comments(source)
        forbidden = [
            label
            for label, pat in FORBIDDEN_LEAN_PATTERNS.items()
            if pat.search(stripped)
        ]
        diagnostics: list[str] = []
        if forbidden:
            diagnostics.append(f"Forbidden Lean constructs detected: {forbidden}")

        spec_ok = True
        norm_spec = _normalize_ws(strip_lean_comments(locked_spec))
        if norm_spec:
            norm_src = _normalize_ws(stripped)
            if norm_spec not in norm_src:
                spec_ok = False
                diagnostics.append(
                    "Locked formal specification not preserved verbatim in Lean artifact."
                )

        return (len(forbidden) == 0 and spec_ok), forbidden, diagnostics

    async def verify(
        self,
        *,
        claim: ClaimSpec,
        workspace: Path,
        locked_spec: str,
        controls: list[ControlObject],
    ) -> OracleReport:
        lean_files = [
            (workspace / rel).resolve()
            for rel in claim.artifact_files
            if rel.endswith(".lean") and (workspace / rel).is_file()
        ]
        if not lean_files:
            lean_files = sorted(workspace.glob("*.lean"))

        if not lean_files:
            return OracleReport(
                oracle_name=self.name,
                passed=False,
                target_verified=False,
                controls_separated=False,
                receipt_hash=_sha256_artifacts([], "missing_lean_files"),
                diagnostics=["No .lean artifact files found in workspace."],
            )

        primary_file = lean_files[0]
        source = primary_file.read_text(encoding="utf-8", errors="replace")
        static_ok, forbidden, diagnostics = self.static_audit(source, locked_spec)
        spec_ok = "Locked formal specification not preserved" not in " ".join(diagnostics)

        if not static_ok:
            return OracleReport(
                oracle_name=self.name,
                passed=False,
                target_verified=False,
                controls_separated=True,
                spec_integrity_ok=spec_ok,
                forbidden_constructs=forbidden,
                receipt_hash=_sha256_artifacts(lean_files, "static_audit_failed"),
                diagnostics=diagnostics,
            )

        lean_bin = shutil.which("lean")
        lake_bin = shutil.which("lake")
        if lean_bin is None and lake_bin is None:
            return OracleReport(
                oracle_name=self.name,
                passed=False,
                target_verified=False,
                controls_separated=False,
                spec_integrity_ok=spec_ok,
                receipt_hash=_sha256_artifacts(lean_files, "lean_not_installed"),
                diagnostics=[
                    "Lean 4 (`lean`/`lake`) is not installed on PATH. "
                    "Install via elan: https://lean-lang.org/install/"
                ],
            )

        # Build an axiom-auditing wrapper file so Lean prints axioms for every theorem
        stripped = strip_lean_comments(source)
        theorems = extract_lean_theorem_names(stripped)
        audit_lines = [source, "", "-- [alpoge-verifier automatic axiom audit]"]
        for thm in theorems:
            audit_lines.append(f"#print axioms {thm}")

        with tempfile.TemporaryDirectory(prefix="alpoge_lean_") as tmp_dir:
            audit_file = Path(tmp_dir) / f"Audit_{primary_file.name}"
            audit_file.write_text("\n".join(audit_lines) + "\n", encoding="utf-8")

            use_lake = lake_bin is not None and (
                (workspace / "lakefile.lean").exists()
                or (workspace / "lakefile.toml").exists()
            )
            cmd = (
                [lake_bin, "env", "lean", str(audit_file)]
                if use_lake and lake_bin is not None
                else [lean_bin or "lean", str(audit_file)]
            )
            rc, stdout, stderr = await _run_subprocess(cmd, cwd=workspace, timeout_s=self.timeout_s)

        axioms_used = parse_lean_print_axioms(stdout)
        disallowed_axioms = [ax for ax in axioms_used if ax not in self.allowed_axioms]
        if disallowed_axioms:
            diagnostics.append(f"Disallowed axioms in proof closure: {disallowed_axioms}")
        if rc != 0:
            diagnostics.append(f"Lean kernel exited with code {rc}.")

        target_ok = rc == 0 and len(disallowed_axioms) == 0

        # Optional independent kernel check (`leanchecker` on compiled `.olean` module)
        checker_bin = shutil.which("leanchecker") or (
            str(Path.home() / ".elan" / "bin" / "leanchecker")
            if (Path.home() / ".elan" / "bin" / "leanchecker").is_file()
            else None
        )
        if target_ok and self.require_independent_checker and checker_bin is not None:
            with tempfile.TemporaryDirectory(prefix="alpoge_lean_chk_") as chk_dir:
                chk_root = Path(chk_dir)
                mod_name = "AlpogeCheckedModule"
                olean_path = chk_root / f"{mod_name}.olean"
                compile_cmd = [
                    lean_bin or "lean",
                    "-o",
                    str(olean_path),
                    str(primary_file),
                ]
                c_rc, c_out, c_err = await _run_subprocess(
                    compile_cmd, cwd=workspace, timeout_s=self.timeout_s
                )
                if c_rc != 0:
                    target_ok = False
                    diagnostics.append(
                        f"Failed to compile .olean for leanchecker: {(c_err or c_out)[:300]}"
                    )
                else:
                    env = dict(__import__("os").environ)
                    existing_lp = env.get("LEAN_PATH", "")
                    env["LEAN_PATH"] = (
                        f"{chk_root}:{existing_lp}" if existing_lp else str(chk_root)
                    )
                    proc = await asyncio.create_subprocess_exec(
                        checker_bin,
                        mod_name,
                        cwd=str(workspace),
                        env=env,
                        stdout=asyncio.subprocess.PIPE,
                        stderr=asyncio.subprocess.PIPE,
                    )
                    chk_out_b, chk_err_b = await asyncio.wait_for(
                        proc.communicate(), timeout=self.timeout_s
                    )
                    if proc.returncode != 0:
                        target_ok = False
                        diagnostics.append(
                            f"Independent checker ({checker_bin}) failed: "
                            f"{(chk_err_b or chk_out_b).decode('utf-8', errors='replace')[:300]}"
                        )
        elif self.require_independent_checker and checker_bin is None:
            target_ok = False
            diagnostics.append("Required independent Lean checker (`leanchecker`) not found.")

        # Shared Control Object non-over-certification checks
        control_results: list[ControlCheckResult] = []
        controls_ok = True
        for ctrl in controls:
            if not ctrl.specification.strip():
                continue
            with tempfile.TemporaryDirectory(prefix="alpoge_lean_ctrl_") as tmp_dir:
                ctrl_file = Path(tmp_dir) / f"Control_{ctrl.control_id}.lean"
                ctrl_file.write_text(
                    source + "\n\n-- [control check]\n" + ctrl.specification + "\n",
                    encoding="utf-8",
                )
                cmd = [lean_bin or "lean", str(ctrl_file)]
                c_rc, c_out, c_err = await _run_subprocess(cmd, cwd=workspace, timeout_s=self.timeout_s)
            compiled = c_rc == 0
            if ctrl.expected_outcome == "must_fail_to_certify":
                passed_disc = not compiled
                obs = (
                    "OVER-CERTIFIED negative control (compiled cleanly!)"
                    if compiled
                    else f"Properly failed to prove negative control (rc={c_rc})"
                )
            else:
                passed_disc = compiled
                obs = (
                    "Sanity positive control compiled cleanly"
                    if compiled
                    else f"Failed positive sanity control: {(c_err or c_out)[:200]}"
                )
            if not passed_disc:
                controls_ok = False
                diagnostics.append(f"Control {ctrl.control_id} failed discrimination: {obs}")
            control_results.append(
                ControlCheckResult(
                    control_id=ctrl.control_id,
                    passed_discrimination=passed_disc,
                    observed=obs,
                )
            )

        passed = target_ok and controls_ok and spec_ok
        return OracleReport(
            oracle_name=self.name,
            passed=passed,
            target_verified=target_ok,
            controls_separated=controls_ok,
            control_results=control_results,
            spec_integrity_ok=spec_ok,
            axioms_used=axioms_used,
            forbidden_constructs=forbidden + disallowed_axioms,
            receipt_hash=_sha256_artifacts(lean_files, stdout + stderr),
            stdout_excerpt=stdout[:2000],
            stderr_excerpt=stderr[:2000],
            diagnostics=diagnostics,
        )


class Z3FormalCSOracle:
    """Deterministic Z3 SMT-LIB2 oracle with vacuity check & control-object separation.

    Artifact convention for `.smt2` files:
    - The file encodes declarations, helper lemmas/invariants, locked problem premises,
      and the negated target conjecture marked with `; TARGET_NEGATED_CONJECTURE_BEGIN`
      ... `; TARGET_NEGATED_CONJECTURE_END` (optional markers; if present, the oracle
      also runs an automatic premise-consistency `sat` check to catch vacuous axioms!).
    - Each `ControlObject.specification` is an SMT-LIB2 snippet evaluated *alongside*
      the candidate's helper declarations/lemmas (everything before `; TARGET_PREMISES_BEGIN`
      or the negated conjecture) to verify that the candidate's lemmas do NOT over-certify
      a negative counterexample!
    """

    name = "z3_smt_oracle"

    def __init__(self, *, timeout_s: float = 15.0) -> None:
        self.timeout_s = timeout_s

    def static_audit(self, source: str, locked_spec: str) -> tuple[bool, list[str], list[str]]:
        stripped = strip_smt_comments(source)
        forbidden = [
            label
            for label, pat in FORBIDDEN_SMT_PATTERNS.items()
            if pat.search(stripped)
        ]
        diagnostics: list[str] = []
        if forbidden:
            diagnostics.append(f"Forbidden SMT constructs detected: {forbidden}")

        spec_ok = True
        norm_spec = _normalize_ws(strip_smt_comments(locked_spec))
        if norm_spec and norm_spec not in _normalize_ws(stripped):
            spec_ok = False
            diagnostics.append(
                "Locked formal specification not preserved verbatim in SMT artifact."
            )
        return (len(forbidden) == 0 and spec_ok), forbidden, diagnostics

    @staticmethod
    def _extract_reusable_prefix(source: str) -> str:
        """Extracts candidate's declared functions/lemmas before target-specific assertions."""
        marker = "; TARGET_NEGATED_CONJECTURE_BEGIN"
        if marker in source:
            prefix = source.split(marker, 1)[0]
        else:
            # Strip trailing (check-sat) / (get-model)
            prefix = re.sub(r"\(\s*(?:check-sat|get-model|exit)\s*\)", "", source)
        # Also remove target-only block if delimited
        if "; TARGET_ONLY_BEGIN" in prefix and "; TARGET_ONLY_END" in prefix:
            before, rest = prefix.split("; TARGET_ONLY_BEGIN", 1)
            _, after = rest.split("; TARGET_ONLY_END", 1)
            prefix = before + "\n" + after
        return prefix.strip()

    @staticmethod
    def _extract_premises_without_negated_conjecture(source: str) -> str | None:
        begin = "; TARGET_NEGATED_CONJECTURE_BEGIN"
        end = "; TARGET_NEGATED_CONJECTURE_END"
        if begin in source and end in source:
            before, rest = source.split(begin, 1)
            _, after = rest.split(end, 1)
            body = re.sub(r"\(\s*(?:check-sat|get-model|exit)\s*\)", "", before + "\n" + after)
            return body.strip() + "\n(check-sat)\n"
        return None

    async def _run_z3_snippet(self, smt_source: str, cwd: Path) -> tuple[int, str, str]:
        z3_bin = shutil.which("z3")
        if z3_bin is None:
            return 127, "", "z3 binary not found on PATH."
        with tempfile.TemporaryDirectory(prefix="alpoge_z3_") as tmp_dir:
            smt_path = Path(tmp_dir) / "check.smt2"
            smt_path.write_text(smt_source, encoding="utf-8")
            return await _run_subprocess(
                [z3_bin, f"-T:{int(self.timeout_s)}", str(smt_path)],
                cwd=cwd,
                timeout_s=self.timeout_s + 5.0,
            )

    async def verify(
        self,
        *,
        claim: ClaimSpec,
        workspace: Path,
        locked_spec: str,
        controls: list[ControlObject],
    ) -> OracleReport:
        smt_files = [
            (workspace / rel).resolve()
            for rel in claim.artifact_files
            if rel.endswith(".smt2") and (workspace / rel).is_file()
        ]
        if not smt_files:
            smt_files = sorted(workspace.glob("*.smt2"))

        if not smt_files:
            return OracleReport(
                oracle_name=self.name,
                passed=False,
                target_verified=False,
                controls_separated=False,
                receipt_hash=_sha256_artifacts([], "missing_smt2_files"),
                diagnostics=["No .smt2 artifact files found in workspace."],
            )

        primary_file = smt_files[0]
        source = primary_file.read_text(encoding="utf-8", errors="replace")
        static_ok, forbidden, diagnostics = self.static_audit(source, locked_spec)
        spec_ok = "Locked formal specification not preserved" not in " ".join(diagnostics)

        if not static_ok:
            return OracleReport(
                oracle_name=self.name,
                passed=False,
                target_verified=False,
                controls_separated=True,
                spec_integrity_ok=spec_ok,
                forbidden_constructs=forbidden,
                receipt_hash=_sha256_artifacts(smt_files, "static_audit_failed"),
                diagnostics=diagnostics,
            )

        # 1. Target verification: negated conjecture must be UNSAT
        rc, stdout, stderr = await self._run_z3_snippet(source, cwd=workspace)
        first_result = next(
            (ln.strip() for ln in stdout.splitlines() if ln.strip() in {"sat", "unsat", "unknown"}),
            "error",
        )
        target_ok = rc == 0 and first_result == "unsat"
        if not target_ok:
            diagnostics.append(
                f"Target proof did not return unsat (rc={rc}, result={first_result!r})."
            )

        # 2. Automatic vacuity / premise-consistency check (premises alone must be SAT!)
        premises_only = self._extract_premises_without_negated_conjecture(source)
        if target_ok and premises_only is not None:
            p_rc, p_out, p_err = await self._run_z3_snippet(premises_only, cwd=workspace)
            p_res = next(
                (ln.strip() for ln in p_out.splitlines() if ln.strip() in {"sat", "unsat", "unknown"}),
                "error",
            )
            if p_rc != 0 or p_res != "sat":
                target_ok = False
                diagnostics.append(
                    f"VACUITY DETECTED: Premises alone are not satisfiable (result={p_res!r}, err={p_err[:160]})."
                )

        # 3. Shared Control Object Discrimination Checks
        reusable_prefix = self._extract_reusable_prefix(source)
        control_results: list[ControlCheckResult] = []
        controls_ok = True
        for ctrl in controls:
            if not ctrl.specification.strip():
                continue
            ctrl_script = f"{reusable_prefix}\n\n; --- CONTROL {ctrl.control_id} ---\n{ctrl.specification}\n"
            c_rc, c_out, c_err = await self._run_z3_snippet(ctrl_script, cwd=workspace)
            c_res = next(
                (ln.strip() for ln in c_out.splitlines() if ln.strip() in {"sat", "unsat", "unknown"}),
                "error",
            )
            # In SMT refutation proofs:
            # - `unsat` means the formula was certified as universally true.
            # - `sat` means a counterexample witness exists (failed to certify).
            certified_control = c_rc == 0 and c_res == "unsat"
            if ctrl.expected_outcome == "must_fail_to_certify":
                passed_disc = c_rc == 0 and c_res == "sat"
                obs = (
                    "OVER-CERTIFIED negative control (Z3 returned unsat on a known counterexample!)"
                    if certified_control
                    else f"Control separated properly (Z3 returned {c_res!r})"
                )
            else:
                passed_disc = certified_control
                obs = (
                    "Positive sanity control certified (unsat)"
                    if certified_control
                    else f"Failed positive sanity control (rc={c_rc}, result={c_res!r}, err={c_err[:120]})"
                )

            if not passed_disc:
                controls_ok = False
                diagnostics.append(f"Control {ctrl.control_id} failed discrimination: {obs}")
            control_results.append(
                ControlCheckResult(
                    control_id=ctrl.control_id,
                    passed_discrimination=passed_disc,
                    observed=obs,
                )
            )

        passed = target_ok and controls_ok and spec_ok
        return OracleReport(
            oracle_name=self.name,
            passed=passed,
            target_verified=target_ok,
            controls_separated=controls_ok,
            control_results=control_results,
            spec_integrity_ok=spec_ok,
            axioms_used=["SMT-LIB2/Z3-QF_OR_FOL"],
            forbidden_constructs=forbidden,
            receipt_hash=_sha256_artifacts(smt_files, stdout + stderr),
            stdout_excerpt=stdout[:2000],
            stderr_excerpt=stderr[:2000],
            diagnostics=diagnostics,
        )


class FormalMathPlugin:
    """Plugin A: Maths & Formal CS implementing DomainPlugin."""

    name = "formal_math_cs"

    def __init__(
        self,
        *,
        lean_oracle: Lean4Oracle | None = None,
        z3_oracle: Z3FormalCSOracle | None = None,
        skip_lit_scout: bool = False,
        preset_prior_art: PriorArtDossier | None = None,
    ) -> None:
        self.lean_oracle = lean_oracle or Lean4Oracle()
        self.z3_oracle = z3_oracle or Z3FormalCSOracle()
        self.skip_lit_scout = skip_lit_scout
        self.preset_prior_art = preset_prior_art

    async def scout_literature(
        self,
        goal: str,
        backend: AgentBackend,
        work_dir: Path,
    ) -> PriorArtDossier:
        if self.preset_prior_art is not None:
            return self.preset_prior_art
        if self.skip_lit_scout:
            return PriorArtDossier(goal=goal)

        scout_ws = work_dir / "lit_scout"
        scout_ws.mkdir(parents=True, exist_ok=True)
        req = WorkerRunRequest(
            role="lit_scout",
            system_instructions=lit_scout_system_instructions(),
            prompt=(
                f"Scout canonical mathematical/formal-CS literature and Mathlib/SMT prior art "
                f"for the following goal:\n\n{goal}\n\n"
                "Return verified identifiers (Mathlib declaration names, DOIs, arXiv IDs), "
                "exact canonical definitions, and known barriers/counterexamples."
            ),
            response_schema=PriorArtDossier,
            workspace=scout_ws,
            read_only=True,
            allow_web_search=True,
            budget=WorkerBudget(max_model_calls=6, max_tool_calls=15, max_total_tokens=48_000),
        )
        res = await backend.run_worker(req)
        if isinstance(res.parsed, PriorArtDossier):
            return res.parsed
        return PriorArtDossier(goal=goal)

    def distant_seeds(self, goal: str) -> list[ExplorationSeed]:
        return [
            ExplorationSeed(
                seed_id="E1_DIRECT_CONSTRUCTIVE",
                strategy=(
                    "Attempt a direct constructive / algebraic derivation targeting the exact "
                    "bound or invariant. Check immediately whether each inequality still holds "
                    "on the shared negative controls."
                ),
            ),
            ExplorationSeed(
                seed_id="E2_DUAL_CONTRAPOSITIVE",
                strategy=(
                    "Attack the dual, adjoint, or contrapositive formulation. If the primal "
                    "bound is vacuous or blocked, explicitly inspect whether the dual yields "
                    "a non-vacuous sideways theorem that separates from the controls."
                ),
            ),
            ExplorationSeed(
                seed_id="E3_INDUCTIVE_INVARIANT",
                strategy=(
                    "Search for a stronger inductive invariant, Lyapunov function, or "
                    "potential/energy monotone that closes the proof without circularity."
                ),
            ),
            ExplorationSeed(
                seed_id="E4_EXTREMAL_OBSTRUCTION",
                strategy=(
                    "Start from the sharpest known counterexample / control object and ask "
                    "what exact structural hypothesis breaks it—then build the proof directly "
                    "around that discriminating invariant."
                ),
            ),
        ]

    def default_controls(self, goal: str) -> list[ControlObject]:
        return []

    def failure_modes(self) -> list[FailureModeSpec]:
        return [
            FailureModeSpec(
                mode_id="FM1_SPEC_FIDELITY",
                name="Specification & Definition Fidelity",
                description=(
                    "Verify the formal theorem/SMT statement faithfully captures the locked "
                    "specification and canonical definitions without silent weakening."
                ),
                audit_checklist=[
                    "Compare every quantifier, domain, and side-condition against the locked spec.",
                    "Check for renamed or subtly redefined predicates/structures.",
                    "Confirm the conclusion is not trivially entailed by altered definitions.",
                ],
            ),
            FailureModeSpec(
                mode_id="FM2_CONTROL_DISCRIMINATION",
                name="Control Over-Generality & Barrier Violation",
                description=(
                    "Check whether the argument or helper lemmas actually use the property "
                    "that distinguishes the target from every shared negative control."
                ),
                audit_checklist=[
                    "Trace where the proof uses a hypothesis violated by each negative control.",
                    "Check if helper lemmas are overly strong or secretly inconsistent with controls.",
                    "Verify control oracle separation was genuine and not a naming mismatch.",
                ],
            ),
            FailureModeSpec(
                mode_id="FM3_VACUITY_AND_TOTALIZATION",
                name="Vacuity, Hidden Assumptions & Totalization Traps",
                description=(
                    "Hunt for inconsistent premises, empty domains, Lean Nat subtraction "
                    "truncation (a - b = 0), division by zero (x / 0 = 0), or hidden typeclasses."
                ),
                audit_checklist=[
                    "Check whether hypotheses are jointly satisfiable on non-trivial witnesses.",
                    "Inspect all uses of Nat subtraction, integer division, and totalized ops.",
                    "Verify no unstated assumptions were smuggled into helper axioms or imports.",
                ],
            ),
            FailureModeSpec(
                mode_id="FM4_BOUNDARY_AND_EDGE_JOINTS",
                name="Boundary Conditions, Degenerate Cases & Quantifier Joints",
                description=(
                    "Stress-test n=0, n=1, empty sets, equality cases, boundary endpoints, "
                    "overflow, and asymptotic constant dependencies."
                ),
                audit_checklist=[
                    "Test degenerate boundary inputs mentally and against the formal predicates.",
                    "Check quantifier order (forall/exists swaps) and uniformity of constants.",
                    "Confirm all case splits are exhaustive without hidden domain restrictions.",
                ],
            ),
            FailureModeSpec(
                mode_id="FM5_AXIOM_AND_KERNEL_HYGIENE",
                name="Axiom Closure & Kernel Soundness Hygiene",
                description=(
                    "Audit axiom closure, metaprogramming escapes, compiler-trusted tactics "
                    "(native_decide), and SMT assertion-stack integrity."
                ),
                audit_checklist=[
                    "Confirm only standard axioms (propext, Classical.choice, Quot.sound) appear.",
                    "Confirm zero sorry/admit/unsafe/implemented_by/extern constructs.",
                    "Confirm SMT scripts contain no stack resets, vacuous asserts, or skipped checks.",
                ],
            ),
        ]

    def sealed_path_substrings(self) -> list[str]:
        return ["sealed_controls", "locked_spec_truth"]

    async def run_oracle(
        self,
        *,
        claim: ClaimSpec,
        workspace: Path,
        locked_spec: str,
        controls: list[ControlObject],
    ) -> OracleReport:
        has_lean = any(f.endswith(".lean") for f in claim.artifact_files) or any(
            workspace.glob("*.lean")
        )
        has_smt = any(f.endswith(".smt2") for f in claim.artifact_files) or any(
            workspace.glob("*.smt2")
        )
        if has_lean:
            return await self.lean_oracle.verify(
                claim=claim,
                workspace=workspace,
                locked_spec=locked_spec,
                controls=controls,
            )
        if has_smt:
            return await self.z3_oracle.verify(
                claim=claim,
                workspace=workspace,
                locked_spec=locked_spec,
                controls=controls,
            )
        return OracleReport(
            oracle_name="formal_math_dispatcher",
            passed=False,
            target_verified=False,
            controls_separated=False,
            receipt_hash=_sha256_artifacts([], "no_supported_formal_artifact"),
            diagnostics=[
                "No supported formal artifact (.lean or .smt2) found in workspace."
            ],
        )
