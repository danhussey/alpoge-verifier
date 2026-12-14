"""CLI for inspecting environment readiness and running Alpöge-style verification runs."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path


def _find_bin(name: str, extra_dirs: list[Path] | None = None) -> str | None:
    found = shutil.which(name)
    if found:
        return found
    for d in extra_dirs or []:
        candidate = d / name
        if candidate.is_file() and os.access(candidate, os.X_OK):
            return str(candidate)
    return None


def _memory_gb() -> float | None:
    if sys.platform == "darwin":
        try:
            out = subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True).strip()
            return int(out) / (1024**3)
        except Exception:
            return None
    return None


def cmd_doctor() -> int:
    """Checks local toolchain availability for Lean 4, Z3, Antigravity SDK, and on-device LLMs."""
    print("=== Alpöge Verifier Environment Doctor ===")
    elan_bin = Path.home() / ".elan" / "bin"
    venv_bin = Path(sys.executable).parent

    checks = {
        "lean": _find_bin("lean", [elan_bin]),
        "lake": _find_bin("lake", [elan_bin]),
        "elan": _find_bin("elan", [elan_bin]),
        "leanchecker": _find_bin("leanchecker", [elan_bin]) or _find_bin("lean4lean", [elan_bin]),
        "z3": _find_bin("z3"),
        "litert-lm": _find_bin("litert-lm", [venv_bin, Path.home() / ".local" / "bin"]),
        "ollama": _find_bin("ollama"),
        "git": _find_bin("git"),
    }
    for name, path in checks.items():
        status = f"OK ({path})" if path else "MISSING"
        print(f"  {name:14s}: {status}")

    try:
        import google.antigravity as ag  # type: ignore[import-not-found]

        print(f"  antigravity   : OK ({getattr(ag, '__file__', 'installed')})")
    except ImportError:
        print("  antigravity   : MISSING (install via `uv sync`)")

    mem = _memory_gb()
    arch = platform.machine()
    mem_str = f"{mem:.1f} GB unified RAM" if mem is not None else "unknown RAM"
    print(f"  hardware      : {sys.platform}/{arch} ({mem_str})")
    if mem is not None and mem < 24.0:
        print(
            "  on-device tip : 16 GB class Mac — prefer Gemma 4 E4B (~3.65 GB) or 12B Q4 "
            "with `max_concurrent_workers=1` (26B requires 24 GB+)."
        )

    models_dir = Path.home() / ".litert-lm" / "models"
    if models_dir.is_dir():
        found_models = sorted(str(p) for p in models_dir.rglob("*.litertlm"))
        print(f"  litert models : {found_models if found_models else 'NONE in ~/.litert-lm/models'}")
    else:
        print("  litert models : NONE (~/.litert-lm/models does not exist yet)")

    api_key_set = bool(os.environ.get("GEMINI_API_KEY"))
    print(
        "  GEMINI_API_KEY: "
        + ("SET" if api_key_set else "UNSET (not needed for on-device LiteRT / Ollama)")
    )
    return 0


def cmd_archive(
    *,
    run_id: str,
    runs_root: Path,
    results_dir: Path,
    traces_dir: Path,
    label: str | None = None,
    extra_run_ids: list[str] | None = None,
) -> int:
    """Promotes final certified outputs to results/<label>/ and compresses all raw
    non-final workspaces, SQLite ledgers, and JSONL audit traces into traces/<label>.tar.gz.
    """
    archive_name = label or run_id
    ledger_dir = (runs_root / "ledger" / run_id).resolve()
    work_dir = (runs_root / "work" / run_id).resolve()
    if not ledger_dir.is_dir():
        print(f"Error: ledger directory not found: {ledger_dir}", file=sys.stderr)
        return 1

    dest_results = (results_dir / archive_name).resolve()
    dest_results.mkdir(parents=True, exist_ok=True)
    traces_dir.mkdir(parents=True, exist_ok=True)

    # 1. Copy final human-readable dossier + certified proofs + blank-slate repros
    manifest_files: list[dict[str, str]] = []

    def _copy_and_hash(src: Path, rel_dst: str) -> None:
        dst = dest_results / rel_dst
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        digest = hashlib.sha256(dst.read_bytes()).hexdigest()
        manifest_files.append({"path": rel_dst, "sha256": digest, "bytes": str(dst.stat().st_size)})

    for name in ("HANDOVER_DOSSIER.md", "HANDOVER_DOSSIER.json"):
        p = ledger_dir / name
        if p.is_file():
            _copy_and_hash(p, name)

    snap_root = ledger_dir / "certified_snapshots"
    if snap_root.is_dir():
        for src in sorted(snap_root.rglob("*")):
            if src.is_file():
                rel = src.relative_to(snap_root)
                _copy_and_hash(src, str(Path("certified_proofs") / rel))

    if work_dir.is_dir():
        for bs_dir in sorted(work_dir.glob("blank_slate_*")):
            claim_name = bs_dir.name.removeprefix("blank_slate_")
            for src in sorted(bs_dir.rglob("*.lean")) + sorted(bs_dir.rglob("*.smt2")):
                if src.is_file():
                    rel = src.relative_to(bs_dir)
                    _copy_and_hash(src, str(Path("blank_slate_repro") / claim_name / rel))

    manifest = {
        "archive_name": archive_name,
        "primary_run_id": run_id,
        "included_trace_runs": [run_id] + list(extra_run_ids or []),
        "files": manifest_files,
    }
    (dest_results / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    # 2. Compress ALL raw ledgers (SQLite + JSONL) and non-final workdirs into traces/<name>.tar.gz
    tar_path = (traces_dir / f"{archive_name}-traces.tar.gz").resolve()
    run_ids_to_pack = [run_id] + [r for r in (extra_run_ids or []) if r != run_id]
    with tarfile.open(tar_path, "w:gz", compresslevel=9) as tf:
        for rid in run_ids_to_pack:
            for sub in ("ledger", "work"):
                src_dir = runs_root / sub / rid
                if src_dir.exists():
                    tf.add(src_dir, arcname=f"{sub}/{rid}")

    print(f"Promoted {len(manifest_files)} certified file(s) -> {dest_results}")
    print(f"Compressed non-final traces ({tar_path.stat().st_size:,} bytes) -> {tar_path}")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="alpoge-verify",
        description="Alpöge-style epistemic verification harness on Google Antigravity SDK.",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("doctor", help="Check local Lean 4, Z3, Antigravity SDK, and on-device readiness.")

    p_arch = sub.add_parser(
        "archive",
        help="Promote final certified results to results/ and compress raw traces into traces/*.tar.gz.",
    )
    p_arch.add_argument("run_id", help="Primary certified run ID to promote.")
    p_arch.add_argument("--label", default=None, help="Archive folder/tarball label (defaults to run_id).")
    p_arch.add_argument("--runs-root", type=Path, default=Path("runs_workflow"))
    p_arch.add_argument("--results-dir", type=Path, default=Path("results"))
    p_arch.add_argument("--traces-dir", type=Path, default=Path("traces"))
    p_arch.add_argument(
        "--include-run",
        action="append",
        default=[],
        help="Additional related/intermediate run IDs to bundle in the compressed traces archive.",
    )

    args = parser.parse_args(argv)
    if args.command == "doctor":
        return cmd_doctor()
    if args.command == "archive":
        return cmd_archive(
            run_id=args.run_id,
            runs_root=args.runs_root,
            results_dir=args.results_dir,
            traces_dir=args.traces_dir,
            label=args.label,
            extra_run_ids=args.include_run,
        )
    return 1


if __name__ == "__main__":
    sys.exit(main())
