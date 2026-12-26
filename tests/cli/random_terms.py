#!/usr/bin/env python3
"""Random equations between typed terms, pinned Lean's kernel against LeanForth's.

Usage: random_terms.py LEAN [--seeds 1,2,3,4] [--count 300] [--leanforth PATH]
  For each seed, Lean makes COUNT equations `l = r` proved by `rfl`, some wrong, prints its
  kernel's verdict of each (tests/cli/random-terms.lean) and exports them all; LeanForth checks
  the export. Every declaration must be accepted where Lean accepts and rejected where Lean
  rejects. A seed gives the same terms on every run. PATH is another build's command, for a
  trial. Prints a line for each seed and each difference; exits 1 when any verdict differs or a
  seed has too few of either kind to say anything.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import lean_rows  # noqa: E402
import toolchain  # noqa: E402
SOURCE = ROOT / "tests" / "cli" / "random-terms.lean"
HEADER = ROOT / "tests" / "cli" / "shared-depths.lean"   # its words up to its first part


def lean_side(lean, folder, seed, count):
    """Lean's verdicts of one seed, and the path of the export."""
    source, export = folder / "random-terms.lean", folder / "random-terms.ndjson"
    header, found, _ = HEADER.read_text(encoding="utf-8").partition("namespace P1\n")
    if not found:
        sys.exit(f"{HEADER}: no line 'namespace P1' to end the words used here")
    source.write_text(header + SOURCE.read_text(encoding="utf-8"), encoding="utf-8")
    rows, exports = lean_rows.run(lean, source, {"RANDOM_TERMS_SEED": str(seed),
                                                 "RANDOM_TERMS_COUNT": str(count)})
    export.write_text(exports["all"], encoding="utf-8")
    return {name: verdict.split(":")[0] for name, verdict in rows.items()}, export


def our_side(command, export):
    """LeanForth's verdicts of the export's declarations."""
    run = subprocess.run([command, "check", "--no-manifest", "--fast", "--json", str(export)],
                         stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600,
                         env=toolchain.gforth_env())
    try:
        return {d["name"]: d["verdict"] for d in json.loads(run.stdout)["declarations"]}
    except (ValueError, KeyError):
        sys.exit(f"no report (exit {run.returncode}): {run.stdout[-500:]}{run.stderr[-500:]}")


def compare(lean, ours, seed, count):
    """The number of faults of one seed, each printed."""
    apart = [name for name in lean if ours.get(name) != lean[name]]
    for name in apart:
        print(f"seed {seed} {name}: Lean {lean[name]}, LeanForth {ours.get(name)}  DIFFERENT")
    accepted = sum(v == "accepted" for v in lean.values())
    print(f"seed {seed}: {accepted} accepted and {len(lean) - accepted} rejected by Lean, "
          f"{len(apart)} different")
    if len(lean) != count or not count / 20 <= len(lean) - accepted <= count / 2:
        print(f"seed {seed}: too few rows, or too few of either kind")
        return len(apart) + 1
    return len(apart)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("lean")
    parser.add_argument("--seeds", default="1,2,3,4")
    parser.add_argument("--count", type=int, default=300)
    parser.add_argument("--leanforth", default=str(ROOT / "bin" / "leanforth"))
    args = parser.parse_args()
    faults = 0
    for seed in args.seeds.split(","):
        with tempfile.TemporaryDirectory() as folder:
            lean, export = lean_side(args.lean, Path(folder), int(seed), args.count)
            faults += compare(lean, our_side(args.leanforth, export), seed, args.count)
    if faults:
        sys.exit(f"{faults} fault(s) against pinned Lean")


main()
