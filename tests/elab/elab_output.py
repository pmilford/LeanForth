#!/usr/bin/env python3
"""bin/leanforth elab -o against pinned Lean's `lean -o`, byte for byte (make test-elab-output).

  python3 tests/elab/elab_output.py --seeds DIR --lean LEAN --gforth GFORTH

Files with and without a `module` header, mutual blocks with and without a nested type,
tests/elab/output/Rich.lean (one of many things) and Kinds.lean (its own code saves a value of every kind of object: that code is run by both), each
part's bytes compared. Then what is written when: nothing for a file with an error, an older file
kept; the JSON lines by their schema; a module file of ours imported by pinned Lean and by elab,
and with --package the package's name in it, as with Lean's --setup.
"""
import argparse, json, os, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402

FILES = ROOT / "tests" / "elab" / "output"
PLAIN = "def two : Nat := 2\ntheorem two_eq : two = 2 := rfl\n"
WRONG = "def two : Nat := 2\ntheorem two_eq : two = 3 := rfl\n"
UNPROVED = "theorem one : 1 = 2 := sorry\n"
USER = "module\npublic import Rich\npublic theorem t (a : Tree Nat) : a.mirror.size = a.size := a.mirror_size\n"
# A block with a nested type, which Lean's kernel adds type by type. The order shows in the file, as with these names
# (found by their hashes) Term16.rec and Body16.one share a node of Lean's map.
NESTED = """prelude
import Init.Prelude
mutual
inductive Term16 where
  | app (args : List Term16) | lam (b : Body16)
inductive Body16 where
  | one (t : Term16) | none
end
"""
# Two more whose order shows: a nested one that is unsafe, and one without a nested type, which Lean's kernel adds as all
# types, all constructors, all recursors (it differs when it is added type by type).
BLOCKS = """prelude
import Init.Prelude
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
"""
UNSAFE = BLOCKS + """mutual
unsafe inductive UA10 where
  | mk (f : UA10 → Nat) (l : List UA10) | q (b : UB10)
unsafe inductive UB10 where
  | mk (f : List UB10 → UA10) | r | s
end
"""
MUTUAL = BLOCKS + """mutual
inductive EA0 : Prop where
  | mk (h : And EA0 EB0) | z
inductive EB0 : Prop where
  | mk (h : EA0) | w (h : Or EA0 EB0)
end
"""
PARTS = ("olean", "olean.server", "olean.private", "ir.sig", "ir")


def report(output):
    """The report's JSON lines: those after the last empty line (Lean's messages come before)."""
    return [json.loads(line) for line in output.rpartition("\n\n")[2].splitlines()]


# Accepted, but a file name with a backslash is in no list of a final run. (Lean reads it only for a path with a folder.)
ODD = 'def t : String := include_str "a\\\\b.txt"\ntheorem odd : 1 = 1 := rfl\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    lean = str(pathlib.Path(options.lean).resolve())
    seeds = str(pathlib.Path(options.seeds).resolve())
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
        ours, leans = pathlib.Path(name, "ours"), pathlib.Path(name, "leans")

        def text(file, content):
            for folder in (ours, leans):
                (folder / f"{file}.lean").write_text(content)

        def by_lean(file, *more):
            return subprocess.run([lean, "-DwarningAsError=true", "-o", f"{file}.olean", *more, f"{file}.lean"],
                                  cwd=leans, text=True, env={**environment, "OUT": "saved", "LEAN_PATH": str(leans)}, capture_output=True)

        def elab(file, *more, path=ours):
            run = subprocess.run(
                [ROOT / "bin" / "leanforth", "elab", "--no-kept", "--seeds", seeds, "-o", f"{file}.olean", *more,
                 "--lean-path", f"{library}:{path}", f"{file}.lean"],
                cwd=ours, env={**environment, "OUT": "saved"}, capture_output=True, text=True)
            return run.returncode, run.stdout

        def files(folder, file):
            return {part: (folder / f"{file}.{part}").read_bytes() for part in PARTS
                    if (folder / f"{file}.{part}").exists()}

        def same_bytes(file, *more, parts, setup=()):
            made = by_lean(file, *setup)
            status, output = elab(file, *more)
            expect(f"{file}: pinned Lean {made.returncode}, elab {status} {made.stderr}", made.returncode == status == 0)
            theirs, own = files(leans, file), files(ours, file)
            other = [part for part in PARTS if theirs.get(part) != own.get(part)]
            expect(f"{file}: {len(own)} parts, other than Lean's: {other}", len(theirs) == parts and not other)
            for part, data in own.items():
                expect(f"{file}.{part}: said with its size", f"  {file}.{part}: {len(data)} bytes\n" in output)
            return made.stdout, output

        for folder in (ours, leans):
            (folder / "saved").mkdir(parents=True)
        text("Plain", PLAIN)
        same_bytes("Plain", parts=1)
        for name, block in (("Nested", NESTED), ("Unsafe", UNSAFE), ("Mutual", MUTUAL)):
            text(name, block)
            same_bytes(name, parts=1)
        for file in ("Rich", "Kinds"):
            text(file, (FILES / f"{file}.lean").read_text())
        same_bytes("Rich", parts=5)
        said, output = same_bytes("Kinds", parts=1)
        expect("Kinds: the errors that its code printed are Lean's", "saved/closure.r" in said and said in output)
        saved = {folder: {f.name: f.read_bytes() for f in (folder / "saved").iterdir()} for folder in (ours, leans)}
        other = [f for f in saved[leans] if saved[ours].get(f) != saved[leans][f]]
        expect(f"Kinds: {len(saved[leans])} files that its code saved, other than Lean's: {other}",
               len(saved[leans]) == 11 and saved[ours].keys() == saved[leans].keys() and not other)

        # The package's name, as Lake gives it.
        (leans / "setup.json").write_text(json.dumps(
            {"name": "Rich", "package": "apack", "isModule": False, "importArts": {}, "dynlibs": [], "plugins": [],
             "options": {}}))
        before = files(ours, "Rich")
        same_bytes("Rich", "--package", "apack", parts=5, setup=("--setup", "setup.json"))
        expect("the package's name is in the bytes", files(ours, "Rich") != before)

        # Imported: by pinned Lean, from the folder of our files alone, and by elab.
        text("User", USER)
        run = subprocess.run([lean, "-DwarningAsError=true", "User.lean"], cwd=ours,
                             env={**environment, "LEAN_PATH": str(ours)}, capture_output=True, text=True)
        expect(f"pinned Lean imports our Rich.olean ({run.returncode}) {run.stdout}", run.returncode == 0)
        by_lean("User")
        status, output = elab("User")
        expect(f"elab imports it ({status})", status == 0 and "\nt: accepted" in output)
        expect("and writes Lean's bytes over it", files(ours, "User") == files(leans, "User"))

        # What is not written. (The older file of the first run stays, as pinned Lean leaves it.)
        kept = files(ours, "Plain")
        text("Plain", WRONG)
        expect("pinned Lean leaves its older file", by_lean("Plain").returncode == 1 and files(leans, "Plain") == kept)
        status, output = elab("Plain", "--json")
        lines = report(output)
        wrong = [line for line in lines if validator.errors(line)]
        expect(f"the JSON lines follow the schema: {wrong[:3]}", lines and not wrong)
        told = [line for line in lines if "moduleFile" in line]
        expect(f"an error: status 1 ({status}), {told}", status == 1 and files(ours, "Plain") == kept and told == [
            {"moduleFile": "Plain.olean", "written": False, "reason": "Lean reported errors", "olderThere": True}])
        text("One", UNPROVED)
        status, output = elab("One", "--strict-axioms")
        expect(f"not proved, --strict-axioms: status 6 ({status}), no file", status == 6 and not files(ours, "One"))
        status, output = elab("One", "--json")
        lines = report(output)
        wrong = [line for line in lines if validator.errors(line)]
        told = [line for line in lines if "moduleFile" in line]
        size = len(files(ours, "One").get("olean", b""))
        expect(f"without it: status 0 ({status}), written, {told}, {wrong}", status == 0 and not wrong and told == [
            {"moduleFile": "One.olean", "written": True, "parts": [{"file": "One.olean", "bytes": size}]}])

        # With --final: the same bytes, told last, after what the run rested on.
        text("Small", "module\npublic theorem small : 1 = 1 := rfl\n")
        by_lean("Small")
        status, output = elab("Small", "--final", "--json")
        lines = report(output)
        wrong = [line for line in lines if validator.errors(line)]
        told = [line for line in lines if "moduleFile" in line]
        theirs, own = files(leans, "Small"), files(ours, "Small")
        expect(f"--final: status 0 ({status}), Lean's five parts, {wrong}", status == 0 and not wrong
               and len(theirs) == 5 and own == theirs)
        expect(f"--final: so said, {told}", told == [{"moduleFile": "Small.olean", "written": True, "parts": [
            {"file": f"Small.{part}", "bytes": len(own.get(part, b""))} for part in PARTS]}]
            and lines[-2].get("format") == "leanforth-elab-rested-on" and "moduleFile" in lines[-1])
        text("Two", UNPROVED)
        status, output = elab("Two", "--final")
        expect(f"--final, not proved: status 6 ({status}), no file", status == 6 and not files(ours, "Two")
               and "module file not written: Two.olean" in output)
        # No list of what the run rested on, no module file; and the list is no part of it, whatever it is called.
        (ours / "a\\b.txt").write_text("t")
        text("Odd", ODD)
        status, output = elab("./Odd", "--final")
        expect(f"--final, no list can be made: status 4 ({status}), no file", status == 4 and not files(ours, "Odd")
               and "module file not written: ./Odd.olean: the run stopped early" in output)
        text("New", "theorem new : 1 = 1 := rfl\n")
        (ours / "l.list").symlink_to("New.olean")
        for name in ("New.olean", "./New.olean", str(ours / "New.ir.sig"), "l.list"):
            status, output = elab("New", "--final", "--rested-on", name)
            expect(f"--rested-on {name}: status 4 ({status}), no file", status == 4 and not files(ours, "New")
                   and ("there is another file" if name == "l.list" else "the run itself reads or writes the file") in output)
        expect("the link stays", (ours / "l.list").is_symlink())
        left = [f.name for f in ours.rglob("*.partial")]
        expect(f"no partial is left: {left}", not left)
    print(f"elab_output: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
