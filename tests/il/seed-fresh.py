#!/usr/bin/env python3
"""Whether fixture seeds are what scripts/dump_ir.lean makes of their sources today.
  python3 tests/il/seed-fresh.py LEAN STEM...
Each STEM of scripts/il_fixtures.py's FIXTURES (init-imports: tests/il/fixtures/InitImports.lean)
is dumped as il_fixtures.py dumps it (its IMPORTS compiled first, its FLAGS given) into a scratch
folder and compared byte for byte with the committed tests/il/fixtures/STEM.seed: the file mode's
records, such as every initialiser of a file's imports (review tr-p3a M4), checked without
writing in the tree. Then the dumper must refuse ExportTwiceB.lean, whose import exports the
same C name (review tr-p3b M2: two definitions of one symbol). Prints "seed-fresh: N of M seeds
as committed"; exit 0 when all are and the refusal holds, 1 otherwise, 4 for an unknown STEM.
"""
import importlib.util
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
spec = importlib.util.spec_from_file_location("il_fixtures", ROOT / "scripts/il_fixtures.py")
fixtures = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixtures)


def fresh(lean, stem, sources):
    """Whether STEM's seed, dumped again, equals the committed one (a message when not)."""
    with tempfile.TemporaryDirectory() as lib:
        env = fixtures.compiled(lean, lib, fixtures.IMPORTS.get(stem, ()))
        out = pathlib.Path(lib) / "fresh.seed"
        source = f"tests/il/fixtures/{sources[stem]}"
        run = subprocess.run([lean, "-DwarningAsError=true", "--run", "scripts/dump_ir.lean", str(out),
                              "--file", source, *fixtures.FLAGS.get(stem, ())],
                             capture_output=True, text=True, cwd=ROOT, env=env)
        committed = (fixtures.FIX / f"{stem}.seed").read_bytes()
        same = run.returncode == 0 and fixtures.without_words(stem, out.read_bytes()) == committed
    if not same:
        print(f"seed-fresh: {stem}.seed differs from the dumper's (exit {run.returncode})")
    return same


def refuses_export_twice(lean):
    """Whether the dumper refuses a file that exports a C name its import exports (exit 1)."""
    with tempfile.TemporaryDirectory() as lib:
        env = fixtures.compiled(lean, lib, ("ExportTwiceA.lean",))
        out = pathlib.Path(lib) / "twice.seed"
        run = subprocess.run([lean, "-DwarningAsError=true", "--run", "scripts/dump_ir.lean", str(out),
                              "--file", "tests/il/fixtures/ExportTwiceB.lean"],
                             capture_output=True, text=True, cwd=ROOT, env=env)
    refused = env is not None and run.returncode == 1 and "lean_il_export_twice" in run.stderr
    if not refused:
        print(f"seed-fresh: ExportTwiceB.lean was not refused (exit {run.returncode})")
    return refused


def main(argv):
    sources = {stem: source for source, stem in fixtures.FIXTURES}
    if len(argv) < 3 or any(s not in sources for s in argv[2:]):
        print(__doc__.strip().splitlines()[1], file=sys.stderr)
        return 4
    good = sum(fresh(argv[1], s, sources) for s in argv[2:])
    print(f"seed-fresh: {good} of {len(argv) - 2} seeds as committed")
    refused = refuses_export_twice(argv[1])
    return 0 if good == len(argv) - 2 and refused else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
