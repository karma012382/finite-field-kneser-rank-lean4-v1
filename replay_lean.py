#!/usr/bin/env python3
"""Replay the Lean 4.37.1 proof via lake build, leanchecker --fresh,
and lean4export + nanoda_bin (with leanexport fallback).
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PUBLIC_DECLS = [
    "FiniteFieldKneserRank.Kneser.actual",
    "FiniteFieldKneserRank.Kneser.hlx",
    "FiniteFieldKneserRank.Bounds.both",
    "FiniteFieldKneserRank.Codes.necessary",
    "FiniteFieldKneserRank.Codes.chain",
    "FiniteFieldKneserRank.Odd.rank",
    "FiniteFieldKneserRank.Odd.unit",
    "FiniteFieldKneserRank.Odd.Example.noRoot",
    "FiniteFieldKneserRank.Odd.Example.singularSelf",
    "FiniteFieldKneserRank.Odd.Example.tri",
    "FiniteFieldKneserRank.Partial.shorten",
    "FiniteFieldKneserRank.Partial.average",
    "FiniteFieldKneserRank.Partial.algebraCost",
    "FiniteFieldKneserRank.CurveCost.places",
    "FiniteFieldKneserRank.CurveCost.cost",
    "FiniteFieldKneserRank.Ternary.witt",
    "FiniteFieldKneserRank.Ternary.singular",
    "FiniteFieldKneserRank.Ternary.noThree",
    "FiniteFieldKneserRank.Ternary.mu36",
    "FiniteFieldKneserRank.Ternary.direct13",
    "FiniteFieldKneserRank.Ternary.mu36_direct",
    "FiniteFieldKneserRank.Orbit.cycleCheck",
    "FiniteFieldKneserRank.Orbit.certificate",
]

PERMITTED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def find_tool(names: list[str], toolchain_bin: Path | None) -> Path | None:
    for name in names:
        if toolchain_bin is not None:
            for cand in (toolchain_bin / name, toolchain_bin / f"{name}.exe"):
                if cand.is_file():
                    return cand
        found = shutil.which(name)
        if found:
            return Path(found)
    return None


def main() -> int:
    root = Path(__file__).resolve().parent
    tc_file = root / "lean-toolchain"
    toolchain = tc_file.read_text(encoding="utf-8").strip()
    print(f"Toolchain: {toolchain}")

    # 1. Build via lake
    r_build = subprocess.run(["lake", "build"], cwd=root, check=False)
    if r_build.returncode != 0:
        print(f"lake build failed with code {r_build.returncode}", file=sys.stderr)
        return r_build.returncode

    # Resolve LEAN_PATH from lake env (cross-platform)
    r_env = subprocess.run(
        ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    )
    lean_path = r_env.stdout.strip()
    r_sys = subprocess.run(
        ["lake", "env", "lean", "--print-prefix"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    )
    tc_bin = Path(r_sys.stdout.strip()) / "bin"
    env = dict(os.environ, LEAN_PATH=lean_path)

    # 2. Replay with leanchecker --fresh
    leanchecker = find_tool(["leanchecker"], tc_bin)
    if leanchecker is None:
        print("leanchecker not found on PATH or toolchain bin", file=sys.stderr)
        return 2
    print(f"Running {leanchecker.name} --fresh -v FiniteFieldKneserRank.Main ...")
    r_lc = subprocess.run(
        [str(leanchecker), "--fresh", "-v", "FiniteFieldKneserRank.Main"],
        cwd=root,
        env=env,
        check=False,
    )
    if r_lc.returncode != 0:
        print(f"leanchecker failed with code {r_lc.returncode}", file=sys.stderr)
        return r_lc.returncode

    # 3. Export via lean4export (fallback to leanexport) and check with nanoda_bin
    exporter = find_tool(["lean4export", "leanexport"], tc_bin)
    nanoda = find_tool(["nanoda_bin"], tc_bin)
    if exporter is None or nanoda is None:
        print(
            "Skipping nanoda_bin check (lean4export/leanexport or nanoda_bin not installed).",
            file=sys.stderr,
        )
        return 3

    with tempfile.TemporaryDirectory(prefix="ff_kneser_rank_") as td:
        exp_path = Path(td) / "FiniteFieldKneserRank.Main.export"
        cfg_path = Path(td) / "nanoda.json"
        print(f"Exporting {len(PUBLIC_DECLS)} declarations via {exporter.name} ...")
        with exp_path.open("wb") as out_f:
            r_exp = subprocess.run(
                [str(exporter), "FiniteFieldKneserRank.Main", "--", *PUBLIC_DECLS],
                cwd=root,
                env=env,
                stdout=out_f,
                stderr=subprocess.PIPE,
                check=False,
            )
        if r_exp.returncode != 0:
            print(r_exp.stderr.decode("utf-8", errors="replace"), file=sys.stderr)
            return r_exp.returncode

        cfg = {
            "export_file_path": str(exp_path),
            "num_threads": 2,
            "permitted_axioms": PERMITTED_AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }
        cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")
        print(f"Checking exported environment with {nanoda.name} ...")
        r_nan = subprocess.run([str(nanoda), str(cfg_path)], cwd=root, check=False)
        if r_nan.returncode != 0:
            return r_nan.returncode

    print("ALL LEAN CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
