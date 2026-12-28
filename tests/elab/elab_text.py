#!/usr/bin/env python3
"""LeanForth texts through bin/leanforth elab (docs/user/LF_TEXT.md; make test-elab-text).

  python3 tests/elab/elab_text.py --seeds DIR --lean LEAN --gforth GFORTH [--write]

Every tests/elab/text/NAME.lf through the user's command: all that is printed is NAME.out, the exit status in its last line. In
them: a notation, a wrong twin and one mistake of each kind, each at its line and column in the .lf text, a file with a `module`
header; and the texts of the review of 2026-12-27 that would deceive: words that nobody would read (hidden, macro, ends-early,
lone-cr, bidi), a statement that the file's own notations, printers and options would print (printed, deep, own-names), variables
that Lean adds (added). Then what other programs say of it: the constants of same.lf are those that pinned Lean makes of same.lean, by name,
type, value and binder names; the JSON report follows its schema and has the statements; a list with a .lf and a .lean file
gives both their verdicts; and same.lf with one word changed is refused, or has another constant. --write makes the .out files
again, to be read before they are committed.
"""
import argparse, json, os, pathlib, re, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
TEXTS = ROOT / "tests" / "elab" / "text"
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402

# same.lf with one thing changed: the text, by what, the status, and what the report or a message says.
ALTERED = [
    ("a  b c +  +     a b +  c +   =", "a  b c +  +     a c +  b +   =", 1, "same.lf:29:4: error: Application type mismatch"),
    ("h ' And.symm ' id Or.elim", "h ' id ' And.symm Or.elim", 1, "error: "),
    ("def base  Nat  :=  3", "def base  Nat  :=  4", 1, "same.lf:"),
    ("p Prod.snd  p Prod.fst  Prod.mk", "p Prod.snd  p Prod.fst", 1, "this value is left over"),
    ("  Nat explicit:[ a b ]\n  a b ^  2 ^", "  Nat explicit:[ b a ]\n  a b ^  2 ^", 7, "different: 1 (powers)"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    lean = str(pathlib.Path(options.lean).resolve())
    prefix = subprocess.run([lean, "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip()
    environment = dict(os.environ, GFORTH=options.gforth)
    environment.pop("LEAN_PATH", None)
    failures = []

    def expect(what, passed, found=""):
        print(f"{'ok' if passed else 'FAILED'}: {what}" + ("" if passed else f"\n{found}"), flush=True)
        failures.extend([] if passed else [what])

    def elab(folder, *arguments):
        """The exit status and all that is printed."""
        run = subprocess.run([ROOT / "bin" / "leanforth", "elab", "--seeds", options.seeds, "--lean-path", f"{prefix}/lib/lean",
                              *arguments], cwd=folder, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return run.returncode, run.stdout

    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name, "text")
        shutil.copytree(TEXTS, folder)
        for path in sorted(folder.glob("*.lf")):
            status, output = elab(folder, path.name)
            told, golden = f"{output}status {status}\n", (TEXTS / path.name).with_suffix(".out")
            if options.write:
                golden.write_text(told)
            expect(f"{path.name} says what {golden.name} has", golden.exists() and told == golden.read_text(), told)

        subprocess.run([lean, "-DwarningAsError=true", "-o", "same.olean", "same.lean"], check=True, cwd=folder)
        status, output = elab(folder, "--compare", "same.olean", "same.lf")
        expect("the constants of same.lf are those of Lean's same.lean",
               status == 0 and "the file's constants are all Lean's\n  equal: 16; " in output, output)
        text = (folder / "same.lf").read_text()
        for old, new, wanted, says in ALTERED:
            assert text.count(old) == 1, old
            (folder / "same.lf").write_text(text.replace(old, new))
            status, output = elab(folder, "--compare", "same.olean", "same.lf")
            expect(f"{new!r} for {old!r}: status {wanted}, {says!r}", status == wanted and says in output, f"{status}\n{output}")
        (folder / "same.lf").write_text(text)

        validator = schema_subset.Validator(json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text()))
        status, output = elab(folder, "--json", "box.lf")
        lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
        wrong = [line for line in lines if validator.errors(line)]
        expect("the JSON report of box.lf follows the schema", status == 0 and lines and not wrong, wrong)
        said = {line["declaration"]: (line.get("statement"), line.get("ofThisFile"), line.get("addedVariables")) for line in lines if "declaration" in line}
        expect("it has the statements, the file's own constants in them, and the variable that Lean added",
               said.get("box_pos") == ("∀ (a b : Nat), 0 < b → 0 < double a + b", ["double"], [])
               and said.get("typo") == ("∀ {m : Nat} (n : Nat), m + n = n + m", [], ["m"]), said)
        expect("and how many Lean texts the file has", [line["leanTexts"] for line in lines if "leanTexts" in line] == [1], lines)

        # A final run says the same of each declaration, in the words of the file's process.
        mark = ", as the file's process printed it"
        for name in ("box.lf", "own-names.lf", "wrong.lf"):
            plain, final = (elab(folder, *more, name) for more in ((), ("--final",)))
            parts = [re.split("\nimported constants: |\nrested on ", run[1])[0].splitlines() for run in (plain, final)]
            parts[1] = [line.replace(mark, "") for line in parts[1] if not line.startswith("FINAL RUN")]
            told = sum(mark in line for line in final[1].splitlines())
            expect(f"--final of {name} has the statements and the notes of the plain run",
                   parts[0] == parts[1] and final[0] in (plain[0], 6) and (told > 0) == (name != "wrong.lf"), f"{plain}\n{final}")
        status, output = elab(folder, "--json", "--final", "box.lf")
        lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
        wrong = [line for line in lines if validator.errors(line)]
        expect("the JSON report of a final run follows the schema and says whose statements they are", status == 0 and not wrong
               and [line["statementHandedOver"] for line in lines if "statement" in line] == [True] * 4, wrong or lines)

        (folder / "list").write_text("box.lf\nwrong.lf\nsame.lean\n")
        status, output = elab(folder, "--all", "list")
        expect("a list of both kinds gives each file's verdict",
               status == 1 and "\nbox.lf: accepted: 4 declarations" in f"\n{output}"
               and "\nwrong.lf: Lean reported errors;" in output and "\nsame.lean: accepted: 16 declarations" in output, output)
    print(f"elab text: {len(failures)} failed" if failures else "elab text: all passed")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
