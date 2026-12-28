#!/usr/bin/env python3
"""bin/leanforth elab --compare beside module files of pinned Lean (make test-elab-modules).

  python3 tests/elab/elab_compare.py --seeds DIR --lean LEAN --gforth GFORTH

A file compiled by pinned Lean, then the same file with one thing other, each compiled under the
one module name. The command itself (scripts/leanforth-run.sh) elaborates the first: beside its
own module file every constant is Lean's, status 0, as text and as JSON; beside an altered one the
constants named are not, status 7. A file with a `module` header, whose module file is in three
parts: its own is Lean's; one whose public part has another constant than its private part is not
compared, status 4. Every line of the JSON report is checked by its schema.
Then --trust-imports (ADR 0026) through the command: its JSON report by the schema, never with --compare,
and given by the command line alone.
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


PARTED = """module
public section
def hid : Nat := 3
theorem hidT : hid = 3 := by rfl
@[expose] def shown : Nat := 4
"""


# Its first line is a comment for Lean, and no option of the command's.
TRUSTING = """--trust-imports
module
import A
theorem t : hid = 3 := hidT
"""


def compiled(lean, folder, text, name="M"):
    (folder / f"{name}.lean").write_text(text)
    subprocess.run([lean, "-R", ".", "-o", f"{name}.olean", f"{name}.lean"], check=True, cwd=folder)
    return folder / f"{name}.olean"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    lean = str(pathlib.Path(options.lean).resolve())
    prefix = subprocess.run([lean, "--print-prefix"], check=True, capture_output=True, text=True)
    library = f"{prefix.stdout.strip()}/lib/lean"
    schema = json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text())
    validator = schema_subset.Validator(schema)
    environment = dict(os.environ, GFORTH=options.gforth)
    environment.pop("LEAN_PATH", None)
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        own, other = pathlib.Path(name, "own"), pathlib.Path(name, "other")
        own.mkdir(), other.mkdir()

        def command(*more, file="M.lean", **variables):
            # --lean-path last: --compare takes its file, and the options go on after it.
            run = subprocess.run(
                [ROOT / "bin" / "leanforth", "elab", "--no-kept", "--seeds", options.seeds, *more, "--lean-path",
                 f"{library}:{own}", file],
                cwd=own, env={**environment, **variables}, capture_output=True, text=True)
            return run.returncode, run.stdout

        def elab(olean, *more, file="M.lean"):
            return command(*more, "--compare", olean, file=file)

        def lines_of(output):
            lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
            wrong = [line for line in lines if validator.errors(line)]
            expect(f"the JSON lines follow the schema: {wrong[:3]}", lines and not wrong)
            return lines

        def report(olean):
            """The status and the comparison's object."""
            status, output = elab(olean, "--json")
            return status, next((line for line in lines_of(output) if "comparedWith" in line), {})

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
        olean = compiled(lean, own, PARTED, "A")
        subprocess.run([lean, "-DwarningAsError=true", "--run",
                        ROOT / "tests" / "elab" / "AlteredParts.lean", own], check=True)
        status, output = elab(olean, file="A.lean")
        expect(f"a module in three parts: status 0 ({status})",
               status == 0 and "the file's constants are all Lean's\n" in output)
        status, output = elab(own / "shown-otherwise" / "A.olean", file="A.lean")
        expect(f"one whose parts differ: status 4 ({status})\n{output}",
               status == 4 and "all Lean's" not in output
               and "part of 'shown' (module A) differ" in output)
        (own / "T.lean").write_text(TRUSTING)
        status, output = command("--trust-imports", "--json", file="T.lean")
        lines = lines_of(output)
        said = [(line["declaration"], line["verdict"], line["axiomsSeen"]) for line in lines if "axiomsSeen" in line]
        expect(f"--trust-imports: status 6 ({status}), t on trust ({said})",
               status == 6 and said == [("t", "accepted on trust", [])])
        expect(f"its summary: {lines[-1]}", lines[-1].get("importsTrusted") is True and lines[-1]["accepted"] == 0
               and lines[-1]["acceptedOnTrust"] == 1 and lines[-1]["importedBelieved"] > 0)
        status, output = elab(olean, "--trust-imports", file="A.lean")
        expect(f"never with --compare: status 4 ({status})", status == 4 and "accepted" not in output)
        status, output = command(file="T.lean", LEANFORTH_TRUST_IMPORTS="1", LEANFORTH_ELAB="--trust-imports")
        expect(f"nothing but the command line gives it: status 0 ({status})",
               status == 0 and "\nt: accepted; axioms: none; " in output and "rust" not in output)
    print(f"elab_compare: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
