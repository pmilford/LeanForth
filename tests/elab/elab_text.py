#!/usr/bin/env python3
"""LeanForth texts through bin/leanforth elab (docs/user/LF_TEXT.md; make test-elab-text).

  python3 tests/elab/elab_text.py --seeds DIR --lean LEAN --gforth GFORTH [--part I/N] [--write]

Every tests/elab/text/NAME.lf through the user's command: all that is printed is NAME.out, the exit status in its last line. In
them: a notation, a wrong twin and one mistake of each kind, each at its line and column in the .lf text, a file with a `module`
header; and the texts of the review of 2026-12-27 that would deceive: words that nobody would read (hidden, macro, ends-early,
lone-cr, bidi), a statement that the file's own notations, printers and options would print (printed, deep, own-names), variables
that Lean adds (added). Then what other programs say of it: the constants of same.lf are those that pinned Lean makes of same.lean, by name,
type, value and binder names; the JSON report follows its schema and has the statements; a list with a .lf and a .lean file
gives both their verdicts; and same.lf with one word changed is refused, or has another constant.

And bin/leanforth convert on tests/elab/convert (docs/user/LF_TEXT.md, "From Lean to LeanForth"): the texts of kinds.lean, which
has every kind of command, of words.lean, which has what stands in words, of pairs.lean, whose parentheses change what is
proved, of steps.lean, which has proofs by steps, of signs.lean, which defines signs, of attributes.lean,
whose attributes have terms and steps in them, of a file with a `module` header and of one that ends with #exit are the .lf files beside them;
elaborated, they have the constants that pinned Lean makes of the Lean files; a file with an error, or with a character that
turns the line, has no text; a list written into a folder has the same texts as each file alone. --write makes the .out files
again, to be read before they are committed. --part I/N takes every N-th of its pieces of work (`work` below) from the I-th on, for runs
side by side: each piece has a folder of its own and needs no other.
"""
import argparse, json, os, pathlib, re, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
TEXTS = ROOT / "tests" / "elab" / "text"
LEAN_FILES = ROOT / "tests" / "elab" / "convert"
sys.path.insert(0, str(ROOT / "tests" / "support"))
sys.path.insert(0, str(ROOT / "tests" / "text"))
import kinds_known  # noqa: E402
import schema_subset  # noqa: E402
from elab_corpus import part  # noqa: E402

# same.lf with one thing changed: the text, by what, the status, and what the report or a message says.
ALTERED = [
    ("a  b c +  +     a b +  c +   =", "a  b c +  +     a c +  b +   =", 1, "same.lf:29:4: error: Application type mismatch"),
    ("h ' And.symm ' id Or.elim", "h ' id ' And.symm Or.elim", 1, "error: "),
    ("def base  Nat  :=  3", "def base  Nat  :=  4", 1, "same.lf:"),
    ("p Prod.snd  p Prod.fst  Prod.mk", "p Prod.snd  p Prod.fst", 1, "this value is left over"),
    ("  Nat explicit:[ a b ]\n  a b ^  2 ^", "  Nat explicit:[ b a ]\n  a b ^  2 ^", 7, "different: 1 (powers)"),
]


CONVERTED = ["blocks.lean", "spellings.lean", "kinds.lean", "words.lean", "pairs.lean", "steps.lean", "arms.lean", "terms.lean", "programs.lean", "options.lean", "signs.lean", "attributes.lean", "quoted.lean", "actions.lean", "names.lean", "open-signs.lean", "places.lean", "blanks.lean", "ownpanic.lean", "Pack/Named.lean", "exit.lean", "section-names.lean", "quotations.lean", "grammar.lean", "helpers.lean", "values.lean", "initialize.lean"]
# How the commands of a file count: a term or a step in the [[ ]] of an attribute is Lean text.
COUNTED = {"attributes.lean": "attributes.lf: 8 commands: 3 translated, 2 with a picture, 3 mixed, 0 still Lean; and 1 comments",
           "programs.lean": "programs.lf: 39 commands: 37 translated, 1 with a picture, 1 mixed, 0 still Lean; and 1 comments",
           "names.lean": "names.lf: 24 commands: 22 translated, 0 with a picture, 2 mixed, 0 still Lean; and 1 comments",
           "actions.lean": "actions.lf: 18 commands: 17 translated, 0 with a picture, 1 mixed, 0 still Lean; and 1 comments",
           "quotations.lean": "quotations.lf: 25 commands: 14 translated, 10 with a picture, 1 mixed, 0 still Lean; and 1 comments",
           "options.lean": "options.lf: 5 commands: 5 translated, 0 with a picture, 0 mixed, 0 still Lean; and 1 comments"}
NO_TEXT = [("broken.lean", 1, "no LeanForth file was written: at 1:29: Lean's parser reports an error behind this place"),
           ("too-deep.lean", 5, "no LeanForth file was written: the run ended before it"),
           ("turned.lean", 2, "no LeanForth file was written: at 1:28: a character that does not show")]
NOT_ASKED = [(["exit.lean"], "convert needs -o FILE.lf"), (["-o", "exit.txt", "exit.lean"], "ends in .lf"),
             (["-o", "b.lf", "exit.lf"], "this is a LeanForth text"), (["-o", "none/such.lf", "exit.lean"], "cannot be written"),
             (["-o", "link.lf", "--write-over", "exit.lean"], "that of a link"),
             (["-o", "own.lf", "exit.lean"], "own.lf is kept: convert did not make it"),
             (["--all", "outside", "-o", "out"], "a file that is not below this folder")]

# What --compare says of a text: all Lean's, and which are so but for the place of a recursive call that Lean notes in a proof
# (termination_by; docs/user/ELAB.md, "a position note").
ALL_LEANS = (0, "the file's constants are all Lean's")
OWN_NAMES = "equal but for a made-up number in its own name"
BOTH_WAYS = ("places.lf", "options.lf", "initialize.lf")   # as objects and as lines: one answer
COMPARED = {"signs.lf": (0, "; equal but for a position note: 2 (ack._unary.eq_def, halves.eq_def)"),
            "quoted.lf": (0, "; equal but for a made-up number in a name that is quoted in it: 1 ("),
            "open-signs.lf": (0, "; equal but for a made-up number in a name that is quoted in it: 2 ("),
            # (the programs of register_option and initialize are constants whose names hold a number made from the command's characters)
            "options.lf": (0, f"; different: 0; only here: 0; only in Lean's: 0; {OWN_NAMES}: 6 ("),
            "initialize.lf": (0, f"; different: 0; only here: 0; only in Lean's: 0; {OWN_NAMES}: 6 ("),
            "actions.lf": (0, "; different: 0; only here: 0; only in Lean's: 0; equal but for the place of a panic: 1 (told)"),
            "places.lf": (0, "; different: 0; only here: 0; only in Lean's: 0; equal but for the place of a panic: 7 ("),
            "blanks.lf": (0, "; equal but for numbers in names that Lean makes up: 1 (_aux_blanks___macroRules_term_Behind!_1); equal but for the place of a panic: 1 (half)")}


# quoted.lf and places.lf with one thing changed: which constant no longer is Lean's. A made-up number counts in a value and in a
# statement; a sign, local or not, that means the other of two variables is seen where a statement uses it, beside the variable that it meant
# before; the text of a panic counts, and so does a number elsewhere in a constant that has one, and every number in a file whose
# function panicWithPos is its own.
SIGN, SECOND = 'local infixl :50 " ≼ " := r end infixl\n\n', "variable\n  α α Prop → → implicit: r\nend variable\n"
OPEN = SIGN.replace("local ", "set_option quotPrecheck false in\n")
UNLIKE = [("quoted", "1 Lean.Name.mkNum\nend which", "2 Lean.Name.mkNum\nend which", "which"),
          ("quoted", "1 Lean.Name.mkNum =", "2 Lean.Name.mkNum =", "named"),
          ("quoted", f"{SECOND}\n{SIGN}", f"{SIGN}{SECOND}\n", "both_ways"),
          ("open-signs", f"{SECOND}\n{OPEN}", f"{OPEN}{SECOND}\n", "both_ways"),
          ("programs", '"a  b"', '"a b"', "texts"),
          ("programs", "opaque hidden2\n  Nat\n:= 3", "opaque hidden2\n  Nat\n:= 4", "hidden2"),
          ("actions", "if\n      continue", "if\n      break", "sum"),
          ("actions", "n 1 + k =>\n      n k", "n 1 + k =>\n      k k", "pairs"),
          ("actions", "s q do-trace[", "q s do-trace[", "told"),
          ("places", "too short", "too long", "third"),
          ("places", "n 2 /", "n 3 /", "half"),
          ("ownpanic", ":= 0 0 0 1 1 0", ":= 0 0 0 2 1 0", "k"),
          ("ownpanic", "0 0 0 1 5 0", "0 0 0 1 6 0", "k_is")]


def unlike(folder, lean, run, expect, stem, old, new, name):
    """An altered text, compared as Lean's objects and as lines (--final)."""
    subprocess.run([lean, "-R", ".", "-o", "built.olean", f"{stem}.lean"], check=True, cwd=folder, stdout=subprocess.DEVNULL)
    text = (folder / f"{stem}.lf").read_text()
    assert text.count(old) == 1, old
    (folder / f"{stem}.lf").write_text(text.replace(old, new))
    for how in ([], ["--final"]):
        status, output = run("elab", folder, "--no-kept", *how, "--compare", "built.olean", f"{stem}.lf")
        expect(f"{stem}.lf with {new!r} for {old!r}{' '.join(['', *how])}: {name} is different",
               status == 7 and f"; different: 1 ({name});" in output, output)


def exchanged(folder, lean, run, expect):
    """The attack on the class of the made-up numbers in names: initialize.lf with the programs of `small` and `large` exchanged. Each
    program is still one of Lean's but for its number; which one fills which constant is not. Then what `initialize` leaves is not Lean's
    list, and no constant of the file is in the class: the two are only here, and the other four, each with its one partner, different."""
    subprocess.run([lean, "-R", ".", "-o", "built.olean", "initialize.lean"], check=True, cwd=folder, stdout=subprocess.DEVNULL)
    text = (folder / "initialize.lf").read_text()
    first, second = "  0 parens IO.mkRef do-run\nend small", "  9 IO.mkRef do-run\nend large"
    assert text.count(first) == 1 and text.count(second) == 1
    (folder / "initialize.lf").write_text(text.replace(first, "  9 IO.mkRef do-run\nend small").replace(second, "  0 parens IO.mkRef do-run\nend large"))
    validator = schema_subset.Validator(json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text()))
    for how in ([], ["--final"]):
        status, output = run("elab", folder, "--no-kept", *how, "--json", "--compare", "built.olean", "initialize.lf")
        lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
        told = [line for line in lines if "comparedWith" in line]
        counts = [{key: group["constants"] for key, group in line["checked"].items() if key in ("different", "onlyHere", "onlyInLean", "renamed")}
                  for line in told]
        expect(f"two programs of `initialize` exchanged are not Lean's{' '.join(['', *how])}", status == 7 and not told[0]["same"]
               and counts == [{"different": 4, "onlyHere": 2, "onlyInLean": 6, "renamed": 0}], f"{status} {counts}")
        expect(f"the report of it follows the schema{' '.join(['', *how])}", not [line for line in lines if validator.errors(line)], output)


# A text whose header has other imports than Lean's file: X has a panicWithPos of its own, whose value is the line, so the same
# words mean another thing there. A text without Lean's own names has no constant that is equal but for the place of a panic.
STATED = '@Eq Nat (@panicWithPos Nat _ "m" 1 2 "t") n'
HEADS = {"X.lean": "prelude\nimport Init.Prelude\nuniverse u\ndef panicWithPos {α : Sort u} [Inhabited α] (m : String) (line col : Nat) "
                   "(t : String) : Nat := line\n",
         "H.lean": f"theorem k (n : Nat) (h : {STATED}) : {STATED} := h\n",
         "H.lf": f"prelude\nimport X\nlean[ theorem k (n : Nat) (h : {STATED}) : {STATED} := h ]lean\n",
         "Order.lean": "import Init.Data.Nat.Basic\nimport Init.Data.List.Basic\ntheorem k : True := trivial\n",
         "Order.lf": "import Init.Data.List.Basic\nimport Init.Data.Nat.Basic\nlean[ theorem k : True := trivial ]lean\n"}
OTHERS = ("  the imports are not those of Lean's file: only here: 1 (public import X); "
          "only in Lean's: 2 (public import Init, public meta import Init)\n")


def heads(folder, lean, library, run, expect):
    """The import lists of a text and of Lean's module file, as objects, as lines (--final) and as JSON."""
    for name, text in HEADS.items():
        (folder / name).write_text(text)
    for name in ("X", "H", "Order"):
        subprocess.run([lean, "-R", ".", "-o", f"{name}.olean", f"{name}.lean"], check=True, cwd=folder)
    for moved, says in ((False, "  equal: 1; "), (True, "; different: 1 (k);")):
        (folder / "H.lf").write_text(HEADS["H.lf"].replace('"m" 1 2', '"m" 4 2') if moved else HEADS["H.lf"])
        for how in ([], ["--final"]):
            status, output = run("elab", folder, "--no-kept", *how, "--lean-path", f"{library}:{folder}", "--compare", "H.olean", "H.lf")
            expect(f"a text with other imports is not Lean's{' '.join(['', *how])}: {says}",
                   status == 7 and OTHERS in output and says in output and "all Lean's" not in output.replace("not all Lean's", ""), output)
    (folder / "Broken.lean").write_text("import\ntheorem k : True := trivial\n")
    status, output = run("elab", folder, "--no-kept", "--compare", "Order.olean", "Broken.lean")
    expect("a header with an error has Lean's error and no more, and is not compared", status == 1 and "PANIC" not in output
           and output.startswith("Broken.lean:1:6: error: ") and "not compared with Order.olean: " in output, output)
    status, output = run("elab", folder, "--no-kept", "--compare", "Order.olean", "Order.lf")
    expect("another order of the imports is a remark, and the constants are Lean's",
           status == ALL_LEANS[0] and ALL_LEANS[1] in output and "\n  the imports are those of Lean's file, listed otherwise (" in output, output)
    status, output = run("elab", folder, "--no-kept", "--json", "--lean-path", f"{library}:{folder}", "--compare", "H.olean", "H.lf")
    lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
    validator = schema_subset.Validator(json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text()))
    wrong = [line for line in lines if validator.errors(line)]
    said = [line["imports"] for line in lines if "imports" in line]
    expect("the JSON report names them and follows the schema", status == 7 and not wrong and said == [
        {"onlyHere": ["public import X"], "onlyInLean": ["public import Init", "public meta import Init"]}], wrong or output)


def conversion(folder, lean, run, expect, write, name):
    """A Lean file of LEAN_FILES converted, and its text run."""
    text = pathlib.Path(name).with_suffix(".lf")
    (folder / text).unlink(missing_ok=True)   # (convert would keep it)
    status, output = run("convert", folder, "-o", str(text), name)
    made = (folder / text).read_text() if (folder / text).exists() else "no file"
    if write:
        (LEAN_FILES / text).write_text(made)
    expect(f"{name} is written as {text}", status == 0 and "\nLeanForth file written, " in output
           and made == (LEAN_FILES / text).read_text(), f"{output}\n{made}")
    expect(f"the commands of {name} are counted", COUNTED.get(name, "") in output, output)
    subprocess.run([lean, "-R", ".", "-o", "built.olean", name], check=True, cwd=folder, stdout=subprocess.DEVNULL)
    wanted, says = COMPARED.get(str(text), ALL_LEANS)
    for how in ([], ["--final"]) if str(text) in BOTH_WAYS else ([],):
        status, output = run("elab", folder, "--no-kept", *how, "--compare", "built.olean", str(text))
        expect(f"{text} has the constants of Lean's {name}{' '.join(['', *how])}", status == wanted and says in output, output)


def not_written(folder, run, expect):
    """What has no text, what convert refuses, and what it keeps."""
    for name, wanted, says in NO_TEXT:
        status, output = run("convert", folder, "-o", "none.lf", name)
        expect(f"{name} has no text", status == wanted and says in output and not (folder / "none.lf").exists(), f"{status}\n{output}")
    (folder / "own.lf").write_text((folder / "exit.lf").read_text().replace("1 1 =", "2 2 ="))
    (folder / "link.lf").symlink_to("exit.lean")
    (folder / "outside").write_text("../exit.lean\n")
    for arguments, says in NOT_ASKED:
        status, output = run("convert", folder, *arguments)
        expect(f"convert {' '.join(arguments)}: {says}", status == 4 and says in output, f"{status}\n{output}")

    expect("the file that is kept is as it was, and so is the link and what it leads to", "2 2 =" in (folder / "own.lf").read_text()
           and (folder / "link.lf").is_symlink() and (folder / "exit.lean").read_text() == (LEAN_FILES / "exit.lean").read_text())
    status, output = run("convert", folder, "-o", "own.lf", "--write-over", "exit.lean")
    expect("--write-over writes over it", status == 0 and (folder / "own.lf").read_text() == (folder / "exit.lf").read_text(), output)


def converted_list(folder, run, expect):
    """All files in one list: the same texts as those of each file alone, which are the ones in LEAN_FILES."""
    (folder / "list").write_text("\n".join(CONVERTED + [name for name, _, _ in NO_TEXT] + ["exit.lf"]) + "\n")
    status, output = run("convert", folder, "--all", "list", "-o", "out", "--json")
    lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
    validator = schema_subset.Validator(json.loads((ROOT / "schemas" / "elab-all-0.1.schema.json").read_text()))
    wrong = [validator.errors(line) for line in lines if validator.errors(line)]
    expect("the lines of a list with texts follow the schema", status == max(wanted for _, wanted, _ in NO_TEXT) and len(lines) == len(CONVERTED) + len(NO_TEXT) + 2 and not wrong, wrong or output)
    written = [line["text"] and line["text"]["written"] for line in lines[:-1]]
    expect("they say which texts were written", written == [True] * len(CONVERTED) + [False] * len(NO_TEXT) + [None]
           and lines[-1]["textsWritten"] == len(CONVERTED), written)
    made = [(folder / "out" / name).with_suffix(".lf") for name in CONVERTED]
    expect("the texts of a list are those of each file alone",
           all(path.exists() and path.read_text() == (LEAN_FILES / name).with_suffix(".lf").read_text() for path, name in zip(made, CONVERTED)))


def with_error(folder, run, expect):
    """A file in which Lean finds an error keeps Lean's status, and its text is written."""
    status, output = run("convert", folder, "--no-kept", "-o", "mistaken.lf", "mistaken.lean")
    expect("a Lean file with an error is converted, with status 1", status == 1 and "internal fault" not in output
           and "not accepted: Lean reported errors" in output and (folder / "mistaken.lf").exists(), output)


def known_forms(_folder, lean, mathlib, expect):
    """Each whole name of src/text/own-kinds.fs is a form of pinned Lean's, or of Mathlib's where that is there (kinds_known.py)."""
    found = kinds_known.strangers(lean, mathlib)
    expect("the forms of own-kinds.fs are Lean's or a library's", found == [], "\n".join(found))
    if not mathlib:
        print("not run: Mathlib's names in own-kinds.fs (--mathlib DIR, a built Mathlib checkout)")


def typed_texts(folder, mathlib, prefix, run, expect):
    """Q( ) and q( ) of Mathlib's own library Qq, the sample of docs/user/LF_PROGRAMS.md."""
    if not mathlib:
        print("not run: typed.lean, which imports Qq (--mathlib DIR, a built Mathlib checkout)")
        return
    library = f"{prefix}/lib/lean:{pathlib.Path(mathlib, '.lake/packages/Qq/.lake/build/lib/lean')}"
    status, output = run("convert", folder, "--lean-path", library, "--write-over", "typed.lean", "-o", "typed.lf")
    expect("typed.lean is written as typed.lf", status == 0 and (folder / "typed.lf").read_text() == (LEAN_FILES / "typed.lf").read_text(), output)
    status, output = run("elab", folder, "--lean-path", library, "typed.lf")
    expect("typed.lf is accepted", status == 0 and "refused: 0" in output, output)


def undescribed(folder, lean, expect):
    """Lean's forms without a descriptor are those whose signs src/text/ask.fs knows by name (tests/text/lean.fs asks each)."""
    printed = subprocess.run([lean, "-DwarningAsError=true", ROOT / "tests" / "text" / "undescribed.lean"], capture_output=True, text=True).stdout
    listed = [line.split()[:2] for line in (ROOT / "tests" / "text" / "undescribed.txt").read_text().splitlines()]
    expect("the forms of Lean without a descriptor are those of undescribed.txt",
           [line.split() for line in printed.splitlines()] == listed, printed)


# A content, the status that each of the three commands gives it, and what all three say.
VERDICTS = [
    ("honest", 0, "t: accepted; axioms: none", ["theorem t : 1 + 1 = 2 := rfl"]),
    ("by-sorry", 6, "t: accepted; NOT PROVED: depends on sorryAx", ["theorem t : (2 : Nat) = 3 := sorry"]),
    ("own-axiom", 6, "t: accepted; NOT PROVED: depends on cheat", ["axiom cheat (P : Prop) : P", "theorem t : (2 : Nat) = 3 := cheat _"]),
    ("by-native", 6, "t: accepted; NOT PROVED: depends on ", ["theorem t : (7 : Nat) < 8 := by native_decide"]),
    ("own-false", 0, "uses of this file: False", ["def False : Prop := (P : Prop) → P → P", "theorem t : False := fun _ h => h"], "prelude\n"),
    ("own-sign", 0, "t: accepted; axioms: none", ['notation:50 a " ≅≅ " b => a = b + 0', "theorem t : 2 ≅≅ 2 := rfl"]),
    ("unfinished", 1, "no declaration counts as accepted", ["theorem u : 1 = 1 := rfl", "theorem t : (2 : Nat) = 3 := by skip"]),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--part", type=part, default=slice(None), metavar="I/N", help="every N-th piece of work from the I-th on")
    parser.add_argument("--mathlib", default="", help="a built Mathlib checkout, only read")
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

    def run(command, folder, *arguments, within=()):
        """The exit status and all that is printed, but for the word that these seeds have no index (elab_index.py looks at it)."""
        done = subprocess.run([*within, ROOT / "bin" / "leanforth", command, "--seeds", options.seeds, "--lean-path", f"{prefix}/lib/lean",
                              *arguments], cwd=folder, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return done.returncode, re.sub("(?m)^leanforth: the seeds are read whole, .*\n", "", done.stdout)

    def elab(folder, *arguments):
        """Within 15 minutes, for a text that takes one at the most: renewal-ring.lf must come to an end."""
        return run("elab", folder, "--no-kept", *arguments, within=("timeout", "-s", "KILL", "900"))

    def says(folder, path):
        status, output = elab(folder, path.name)
        told, golden = re.sub("(?m)^the checker ran as .*\n", "", f"{output}status {status}\n"), (TEXTS / path.name).with_suffix(".out")
        if options.write:
            golden.write_text(told)
        expect(f"{path.name} says what {golden.name} has", golden.exists() and told == golden.read_text(), told)

    def same(folder):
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

    def reports(folder):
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

        status, output = elab(folder, "--json", "--final", "box.lf")
        lines = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
        wrong = [line for line in lines if validator.errors(line)]
        expect("the JSON report of a final run follows the schema and says whose statements they are", status == 0 and not wrong
               and [line["statementHandedOver"] for line in lines if "statement" in line] == [True] * 4, wrong or lines)

    def final_like_plain(folder, text_file):
        """A final run says the same of each declaration, in the words of the file's process."""
        mark = ", as the file's process printed it"
        plain, final = (elab(folder, *more, text_file) for more in ((), ("--final",)))
        parts = [re.split("\nimported constants: |\nrested on ", run[1])[0].splitlines() for run in (plain, final)]
        parts[1] = [line.replace(mark, "") for line in parts[1] if not line.startswith("FINAL RUN")]
        told = sum(mark in line for line in final[1].splitlines())
        expect(f"--final of {text_file} has the statements and the notes of the plain run",
               parts[0] == parts[1] and final[0] in (plain[0], 6) and (told > 0) == (text_file != "wrong.lf"), f"{plain}\n{final}")

    def checked(folder):
        """check FILE.lf: the final run of elab, whatever the text says; the older reader by a switch alone."""
        paths = "--seeds", options.seeds, "--lean-path", f"{prefix}/lib/lean"
        final = elab(folder, "--final", "box.lf")
        expect("check box.lf is elab --final box.lf", run("check", folder, "box.lf") == final and "\nFINAL RUN" in f"\n{final[1]}", final[1])
        status, output = run("check", folder, "wrong.lf")
        expect("check of a wrong text: status 1, and a final run", status == 1 and "FINAL RUN" in output and ": accepted; axioms" not in output, output)
        (folder / "old.lf").write_text("\\ a comment\n\n  kernel-form\ntheorem identity\n  Prop implicit: P\n  P explicit: proof\n  P\n:=\n  proof\nend identity\n")
        (folder / "later.lf").write_text("theorem t  1 1 =  :=  rfl  end t\nkernel-form\n")
        def plain(*arguments):
            done = subprocess.run([ROOT / "bin" / "leanforth", "check", *arguments], cwd=folder, env=environment, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            return done.returncode, done.stdout
        expect("--old-text needs no seeds", plain("--old-text", "old.lf")[0] == 0 and "\n  identity : " in plain("--old-text", "old.lf")[1], plain("--old-text", "old.lf"))
        for name in ("old.lf", "later.lf"):
            status, output = run("check", folder, name)
            expect(f"check {name}: refused, and the switch named", status == 1 and "this begins an older text, which check --old-text FILE.lf reads" in output, output)
        for arguments, says in ((("--kept", "box.lf"), "--kept is not given with --final"), (("--trust-imports", "box.lf"), "a final run takes nothing on trust"),
                                (("box.lf", "same.lean"), "usage: check "), (("-o", "x.lf", "same.lean"), "usage: check ")):
            status, output = plain(*paths, *arguments)
            expect(f"check {' '.join(arguments)}: status 4", status == 4 and says in output, output)
        status, output = plain("--elab-data", "none", "box.lf")
        expect("with a library's data the older reader has the text", status == 4 and "FINAL" not in output and "usage: check [--lean-path" not in output, output)

    def judged(output):
        """What a final run says of the declarations: not where the file lies, what it read, or (of a text alone) what they state."""
        report = output.partition("---- LeanForth's report ----\n")[2]
        return [line for line in report.splitlines() if not line.startswith(("Can change", "rested on", "Gforth ", "  ", "the checker ran", "(The number"))]

    def one_verdict(folder, name, status, says, commands, head=""):
        """One content by check, by elab --final, and by elab --final of the Lean file: one status, one report."""
        (folder / f"{name}.lean").write_text(head + "\n".join(commands) + "\n")
        (folder / f"{name}.lf").write_text(head + "\n".join(f"lean[ {command} ]lean" for command in commands) + "\n")
        text = run("check", folder, f"{name}.lf")
        expect(f"check of {name}: status {status}", text[0] == status and says in text[1], text[1])
        expect(f"elab --final of {name}.lf says the same", elab(folder, "--final", f"{name}.lf") == text, text[1])
        lean_file = elab(folder, "--final", f"{name}.lean")
        expect(f"so does elab --final of {name}.lean", (lean_file[0], judged(lean_file[1])) == (status, judged(text[1])) and judged(text[1]), f"{text[1]}\n{lean_file[1]}")

    def both_kinds(folder):
        (folder / "list").write_text("box.lf\nwrong.lf\nsame.lean\n")
        status, output = elab(folder, "--all", "list")
        expect("a list of both kinds gives each file's verdict",
               status == 1 and "\nbox.lf: accepted: 4 declarations" in f"\n{output}"
               and "\nwrong.lf: Lean reported errors;" in output and "\nsame.lean: accepted: 16 declarations" in output, output)

    # Pieces of work, each with the folder that it gets a copy of.
    work = [(TEXTS, says, path) for path in sorted(TEXTS.glob("*.lf"))] + [(TEXTS, same), (TEXTS, reports), (TEXTS, both_kinds), (TEXTS, checked)]
    work += [(None, one_verdict, *row) for row in VERDICTS]
    work += [(TEXTS, final_like_plain, name) for name in ("box.lf", "own-names.lf", "wrong.lf")]
    work += [(LEAN_FILES, conversion, lean, run, expect, options.write, name) for name in CONVERTED]
    work += [(LEAN_FILES, unlike, lean, run, expect, *row) for row in UNLIKE] + [(LEAN_FILES, exchanged, lean, run, expect)]
    work += [(LEAN_FILES, not_written, run, expect), (LEAN_FILES, converted_list, run, expect)]
    work += [(LEAN_FILES, with_error, run, expect), (LEAN_FILES, undescribed, lean, expect),
             (None, known_forms, lean, options.mathlib, expect), (LEAN_FILES, typed_texts, options.mathlib, prefix, run, expect)]
    work += [(None, heads, lean, f"{prefix}/lib/lean", run, expect)]
    for source, piece, *given in work[options.part]:
        with tempfile.TemporaryDirectory() as name:
            folder = pathlib.Path(name, "work")
            shutil.copytree(source, folder) if source else folder.mkdir()
            piece(folder, *given)
    print(f"elab text: {len(failures)} failed" if failures else "elab text: all passed")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
