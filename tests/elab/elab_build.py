#!/usr/bin/env python3
"""bin/leanforth build against Lean's own module files, byte for byte (make test-elab-build).

  python3 tests/elab/elab_build.py --seeds DIR --lean LEAN --gforth GFORTH [--limit N] [--jobs N]

The first files of Init (50), made from their sources alone into a new folder: each of their five
parts is compared with the one that Lean ships, and LEAN_PATH names a folder with other files of
these names, which must not matter. Then on private copies of the first five sources: parts that
somebody deletes or writes over while the build runs change nothing in the modules after them; a
file with a wrong theorem is not written, what imports it is not tried, what came before stays.
The JSON lines follow schemas/build-0.1.schema.json. Hostile modules and messages:
tests/bridge/built.fs and tests/cli/build.fs.
"""
import argparse, json, os, pathlib, shutil, subprocess, sys, tempfile, time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402

PARTS = ("olean", "olean.server", "olean.private", "ir.sig", "ir")
# As Lean's own build gives them for its library (src/lakefile.toml).
OPTIONS = ["-D", "interpreter.prefer_native=false", "-D", "pp.rawOnError=true",
           "-D", "internal.parseQuotWithCurrentStage=true", "-D", "linter.coreInternal=true"]
FIRST = ("Prelude", "Coe", "Notation", "Tactics", "SizeOf")
WRONG = "\ntheorem wrong : Eq Nat.zero (Nat.succ Nat.zero) := rfl\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--limit", type=int, default=50)
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    lean = str(pathlib.Path(options.lean).resolve())
    prefix = pathlib.Path(subprocess.run([lean, "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip())
    library, sources = prefix / "lib" / "lean", prefix / "src" / "lean"
    schema = json.loads((ROOT / "schemas" / "build-0.1.schema.json").read_text())
    validator = schema_subset.Validator(schema)
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        top = pathlib.Path(name)
        other = top / "other" / "Init"
        other.mkdir(parents=True)
        for part in PARTS:
            (other / f"Prelude.{part}").write_text("no module file")
        environment = dict(os.environ, GFORTH=options.gforth, LEAN_PATH=str(other.parent),
                           LEANFORTH_SEEDS=str(pathlib.Path(options.seeds).resolve()))

        def build(target, source, folder, *more, meanwhile=None):
            command = [ROOT / "bin" / "leanforth", "build", target, "--source", source, "-o", folder, "--json",
                       "--jobs", str(options.jobs), *OPTIONS, *more]
            with open(top / "output", "w") as output:
                run = subprocess.Popen(command, env=environment, stdin=subprocess.DEVNULL, stdout=output,
                                       stderr=subprocess.STDOUT)
                if meanwhile:
                    meanwhile(run, folder)
                status = run.wait()
            lines = []
            for line in (top / "output").read_text().splitlines():
                try:
                    lines.append(json.loads(line))
                except ValueError:
                    expect(f"a line that is no JSON: {line[:200]}", line.startswith("the checker ran as"))
            wrong = [line for line in lines if validator.errors(line)]
            expect(f"{target}: {len(lines)} JSON lines by their schema: {str(wrong[:2])[:300]}", lines and not wrong)
            return status, lines

        def compared(folder, names):
            """The parts of these modules that are not Lean's bytes, or not there."""
            files = [f"{module.replace('.', '/')}.{part}" for module in names for part in PARTS]
            return [file for file in files if not (folder / file).exists()
                    or (folder / file).read_bytes() != (library / file).read_bytes()]

        # The first files of Init.
        folder = top / "first"
        status, lines = build("Init", sources, folder, "--limit", str(options.limit))
        modules, last = lines[:-1], lines[-1]
        expect(f"Init --limit {options.limit}: status 0 ({status}), all accepted: {last}", status == 0
               and last["modules"] == last["accepted"] == len(modules) == options.limit)
        differ = compared(folder, [line["module"] for line in modules])
        expect(f"{len(modules) * len(PARTS)} parts, other than Lean's: {differ[:5]}", not differ)
        there = [file for file in folder.rglob("*") if file.is_file()]
        expect(f"nothing else is there: {len(there)} files", len(there) == len(modules) * len(PARTS))
        first = modules[0]
        expect(f"Init.Prelude: its own axioms told: {first['axioms']}, {first['relaxed']} by the relaxed check",
               first["module"] == "Init.Prelude" and "sorryAx" in first["axioms"] and first["relaxed"] > 0)
        status, lines = build("Init", sources, folder, "--limit", "1")
        expect(f"a second build into it: status 4 ({status}), {lines}", status == 4 and "stopped" in lines[-1])

        # Private copies of the first five sources.
        def copied(where):
            (top / where / "Init").mkdir(parents=True)
            for module in FIRST:
                shutil.copy(sources / "Init" / f"{module}.lean", top / where / "Init")
            return top / where

        def meddle(run, folder):
            last_part = folder / "Init" / "Prelude.ir"
            while run.poll() is None and not last_part.exists():
                time.sleep(0.05)
            time.sleep(0.2)
            (folder / "Init" / "Prelude.ir.sig").unlink()
            (folder / "Init" / "Prelude.olean").write_text("no module file")

        source, folder = copied("meddled"), top / "meddled-out"
        status, lines = build("Init.SizeOf", source, folder, meanwhile=meddle)
        differ = compared(folder, [f"Init.{module}" for module in FIRST])
        expect(f"parts taken away and written over during the build: status 0 ({status}), only these differ: {differ}",
               status == 0 and differ == ["Init/Prelude.olean", "Init/Prelude.ir.sig"])

        source, folder = copied("wrong"), top / "wrong-out"
        with open(source / "Init" / "Coe.lean", "a") as file:
            file.write(WRONG)
        status, lines = build("Init.SizeOf", source, folder)
        told = {line["module"]: line for line in lines[:-1]}
        expect(f"a wrong theorem in Init.Coe: status 1 ({status}): {str(told.get('Init.Coe'))[:300]}", status == 1
               and told["Init.Prelude"]["status"] == 0 and told["Init.Coe"]["status"] == 1)
        expect("what imports it is not tried", "not tried: it imports " in told["Init.SizeOf"]["reason"])
        there = sorted(file.name for file in folder.rglob("*") if file.is_file())
        expect(f"only Init.Prelude's parts are there: {there}", there == sorted(f"Prelude.{part}" for part in PARTS)
               and not compared(folder, ["Init.Prelude"]))
    print(f"elab_build: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
