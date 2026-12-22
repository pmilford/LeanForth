#!/usr/bin/env python3
"""bin/leanforth elab --compare beside module files of pinned Lean (make test-elab-modules).

  python3 tests/elab/elab_compare.py --seeds DIR --lean LEAN --gforth GFORTH

A file compiled by pinned Lean, then the same file with one thing other, each compiled under the
one module name. The command itself (scripts/leanforth-run.sh) elaborates the first: beside its
own module file every constant is Lean's, status 0, as text and as JSON; beside an altered one the
constants named are not, status 7. Every line of the JSON report is checked by its schema.
"""
import argparse, json, os, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402

# The constants Lean makes of `ack` hold source text (a Syntax) in their metadata, in
# `ack._unary.eq_def`: its recursive calls, marked for `termination_by`. With such constants never
# found equal (the planted fault s2-syntax-never-equal) the first three lines fail.
TEXT = """def imp (a : Nat) (b : Nat) : Nat := a + b
abbrev ab : Nat := 3
theorem pairs : (fun ((a, b) : Nat × Nat) => a + b) (1, 2) = 3 := rfl
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => ack m 1
  | m+1, n+1 => ack m (ack (m+1) n)
termination_by m n => (m, n)
theorem th (p : Prop) (h : p) : p := h
inductive T where | a | b (n : Nat)
unsafe def uu (n : Nat) : Nat := n
"""
# The text replaced, by what, the report's group and part, the first constant it names.
ALTERED = [
    ("imp (a : Nat)", "imp {a : Nat}", "otherBinders", "checked", "imp"),
    ("(p : Prop) (h : p) : p := h", "(p : Prop) (k : p) : p := k", "otherBinders", "checked", "th"),
    ("abbrev ab", "def ab", "otherBinders", "checked", "ab"),
    (":= rfl", ":= by decide", "otherProof", "checked", "pairs"),
    ("a + b\nabbrev", "b + a\nabbrev", "different", "checked", "imp"),
    ("Nat := n\n", "Nat := 0\n", "different", "unsafeOrPartial", "uu"),
]


def compiled(lean, folder, text):
    (folder / "M.lean").write_text(text)
    subprocess.run([lean, "-R", ".", "-o", "M.olean", "M.lean"], check=True, cwd=folder)
    return folder / "M.olean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    lean = str(pathlib.Path(options.lean).resolve())
    prefix = subprocess.run([lean, "--print-prefix"], check=True, capture_output=True, text=True)
    library = f"{prefix.stdout.strip()}/lib/lean"
    schema = json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text())
    # The validator has no oneOf: one validator for each kind of line.
    kinds = [schema_subset.Validator({**kind, "$defs": schema["$defs"]}) for kind in schema["oneOf"]]
    environment = dict(os.environ, GFORTH=options.gforth)
    environment.pop("LEAN_PATH", None)
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        own, other = pathlib.Path(name, "own"), pathlib.Path(name, "other")
        own.mkdir(), other.mkdir()

        def elab(olean, *more):
            # --lean-path last: --compare takes its file, and the options go on after it.
            run = subprocess.run(
                [ROOT / "bin" / "leanforth", "elab", "--seeds", options.seeds, *more, "--compare",
                 olean, "--lean-path", library, "M.lean"],
                cwd=own, env=environment, capture_output=True, text=True)
            return run.returncode, run.stdout

        def report(olean):
            """The status and the comparison's object."""
            status, output = elab(olean, "--json")
            lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
            wrong = [line for line in lines if sum(not kind.errors(line) for kind in kinds) != 1]
            expect(f"the JSON lines follow the schema: {wrong[:3]}", lines and not wrong)
            return status, next((line for line in lines if "comparedWith" in line), {})

        olean = compiled(lean, own, TEXT)
        status, output = elab(olean)
        expect(f"its own module file: status 0 ({status})", status == 0)
        expect("the text says so", "the file's constants are all Lean's\n  equal: " in output)
        status, found = report(olean)
        expect(f"the same as JSON: status 0 ({status})", status == 0 and found.get("same") is True)
        for old, new, group, part, constant in ALTERED:
            assert TEXT.count(old) == 1, old
            status, found = report(compiled(lean, other, TEXT.replace(old, new)))
            first = found.get(part, {}).get(group, {}).get("first", [])
            expect(f"{new!r} for {old!r}: status 7 ({status}), {group} has {constant} ({first})",
                   status == 7 and found.get("same") is False and constant in first)
    print(f"elab_compare: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
