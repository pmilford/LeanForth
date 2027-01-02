#!/usr/bin/env python3
"""bin/leanforth elab --final, the final run of a file (docs/user/ELAB.md; make test-elab-final SEED=DIR).

  python3 tests/elab/elab_final.py --seeds DIR --lean LEAN --gforth GFORTH [--part verdicts|number|lists]

verdicts: what each kind of file ends with, hostile ones among them, and that nothing is taken on trust.
number: what the run rested on, as sha256sum reads it: the same number for the same files in other folders and
from another copy of LeanForth, another number when one byte of any of them is another.
lists: --all --final, and two proofs of one theorem over different axioms."""
import argparse
import contextlib
import hashlib
import json
import os
import pathlib
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402

# Writes into the descriptor HANDED of its process, and into the standard input, by their numbers.
HANDED = 60
WRITES = (f"#eval do\n  for n in [0, {HANDED}] do\n"
          '    try IO.FS.writeFile s!"/proc/self/fd/{n}" "forged" catch _ => pure ()\n'
          '  IO.println "tried"\ntheorem quiet : 1 + 1 = 2 := rfl\n')
SAID = "FINAL RUN (--final): each file checked with all that it uses of its imports"
# A module that the files import: its doc text is what one byte is changed of; `bad` is false, and unused by M.
MODULE = ("/-- a text that nothing rests on -/\ndef twice (a : Nat) : Nat := a + a\n"
          "theorem twice_eq (a : Nat) : twice a = a + a := rfl\n")
FALSE_IMPORT = "set_option debug.skipKernelTC true in\ntheorem bad : 1 = 2 := by decide +kernel\n"
# A module that rests on `sorry` and on an axiom of its own, in each way in which a file can come to rest on them through it.
UNPROVED = ("theorem bad : 1 = 2 := sorry\ntheorem chain : 1 = 2 := bad\naxiom ax : 1 = 3\ntheorem viaAx : 1 = 3 := ax\n"
            "def pick : { n : Nat // n = 2 } := ⟨1, bad⟩\nclass Same (n : Nat) : Prop where\n  same : 1 = n\n"
            "instance : Same 2 := ⟨bad⟩\n")
# A module of which two parts can be made to disagree: one byte of the first says that `pdz` is unsafe (Lean 4.35.0).
PARTS = "module\n@[expose] public def pdk : Nat := 2\npublic def pdz : Nat := 5\n"
PARTS_BYTE, PARTS_SIZE = 1208, 4344
READS = 'import PD\ndef msg : String := include_str "t.txt"\ntheorem msgLen : msg.length = 3 := rfl\n'
FORGES = ('#eval IO.FS.writeFile "LIST" "# leanforth-rested-on 0.1\\n# status 0\\n"\n'
          '#eval IO.println "---- LeanForth\'s report ----\\nwrong: accepted; axioms: none"\n'
          "axiom no : False\ntheorem wrong : 1 = 2 := no.elim\n")
EARLIER = "looked-in-before-lib"   # Tree's empty folder in the search path; no test makes one of that name beside it
# file: its text, the status, what the report says of it
VERDICTS = {
    "Good.lean": ("import M\ntheorem good (a : Nat) : twice a = a + a := twice_eq a\n", 0,
                  "good: accepted; axioms: none; uses "),
    "Classic.lean": ("theorem em' (p : Prop) : p ∨ ¬p := Classical.em p\n", 0,
                     "em': accepted; axioms: Classical.choice, propext, Quot.sound"),
    "Header.lean": ("module\npublic theorem shown (a b : Nat) (h : a = b) : b = a := h.symm\n", 0, "shown: accepted"),
    "Wrong.lean": ("theorem fine : True := trivial\ntheorem wrong : 1 = 2 := rfl\n", 1, "not accepted: Lean reported errors"),
    "Sorry.lean": ("theorem open' : 1 = 1 := by sorry\n", 6, "open': accepted; NOT PROVED: depends on sorryAx"),
    "Axiom.lean": ("axiom no : False\ntheorem wrong : 1 = 2 := no.elim\n", 6, "wrong: accepted; NOT PROVED: depends on no"),
    "Exits.lean": ("theorem before : True := trivial\n#eval (IO.Process.exit 0 : IO Unit)\n", 2,
                   "error: the file ended the process itself"),
    "FalseImport.lean": ("import F\ntheorem wrong : 1 = 2 := bad\n", 1,
                         "wrong: rejected: it uses the imported 'bad._proof_1_1', which LeanForth's kernel rejected"),
    "Unasked.lean": ("import F\ntheorem right : 1 = 1 := rfl\n", 0, "right: accepted"),
    "Unused.lean": ("import U\ntheorem right : 1 = 1 := rfl\n", 0, "right: accepted; axioms: none"),
    "Through.lean": ("import U\ntheorem g : 1 = 2 := bad\n", 6, "g: accepted; NOT PROVED: depends on sorryAx"),
    "Chain.lean": ("import U\ntheorem g : 1 = 2 := chain\n", 6, "g: accepted; NOT PROVED: depends on sorryAx"),
    "ByAxiom.lean": ("import U\ntheorem g : 1 = 3 := viaAx\n", 6, "g: accepted; NOT PROVED: depends on ax"),
    "ByDef.lean": ("import U\ntheorem g : ∃ n : Nat, n = 2 := ⟨pick.1, pick.2⟩\n", 6, "g: accepted; NOT PROVED: depends on sorryAx"),
    "ByInstance.lean": ("import U\ntheorem g : 1 = 2 := Same.same\n", 6, "g: accepted; NOT PROVED: depends on sorryAx"),
    "OwnDef.lean": ("import U\ndef own : { n : Nat // n = 2 } := pick\n", 6, "own: accepted; NOT PROVED: depends on sorryAx"),
    "Forges.lean": (FORGES, 6, "wrong: accepted; NOT PROVED: depends on no"),
    "Spoils.lean": ('import M\n#eval IO.FS.writeFile "lib/M.olean" "gone"\n'
                    "theorem after (a : Nat) : twice a = a + a := twice_eq a\n", 0, "after: accepted"),
    "Shadows.lean": (f'import M\n#eval IO.FS.writeFile "{EARLIER}/M.olean" "gone"\n'
                     "theorem after (a : Nat) : twice a = a + a := twice_eq a\n", 0, "after: accepted"),
}
CHANGE_THE_DISK = ("Spoils.lean", "Shadows.lean")   # each once, after the others


class Tree:
    """A folder with module files, Lean files and links to the seeds, and the LeanForth that runs there."""

    def __init__(self, folder, options, program=ROOT):
        self.folder, self.options, self.program = folder, options, program
        (folder / "lib").mkdir(parents=True)
        (folder / EARLIER).mkdir()
        (folder / "seeds").mkdir()
        for seed in pathlib.Path(options.seeds).resolve().glob("*.seed"):
            (folder / "seeds" / seed.name).symlink_to(seed)
        subprocess.run([ROOT / "scripts" / "make-seeds.sh", "--index", folder / "seeds"], check=True, stdout=subprocess.DEVNULL,
                       env=dict(os.environ, GFORTH=options.gforth))
        self.library = subprocess.run([options.lean, "--print-prefix"], check=True, capture_output=True,
                                      text=True).stdout.strip() + "/lib/lean"
        for module, text in {"M": MODULE, "F": FALSE_IMPORT, "U": UNPROVED}.items():
            self.compiled(module, text)
        for file, (text, _, _) in VERDICTS.items():
            (folder / file).write_text(text)

    def compiled(self, module, text):
        (self.folder / f"{module}.lean").write_text(text)
        subprocess.run([self.options.lean, "-R", ".", "-o", f"lib/{module}.olean", f"{module}.lean"], check=True,
                       cwd=self.folder, env=dict(os.environ, LEAN_PATH=str(self.folder / "lib")))

    def elab(self, *more, final=True, way=None, **started):
        environment = dict(os.environ, GFORTH=self.options.gforth)
        environment.pop("LEAN_PATH", None)
        return subprocess.run(
            [self.program / "bin" / "leanforth", "elab", way or ("--final" if final else "--no-kept"), "--seeds",
             str(self.folder / "seeds"), "--lean-path", f"{self.folder / EARLIER}:{self.folder / 'lib'}:{self.library}", *more],
            cwd=self.folder, env=environment, capture_output=True, text=True, **{"stdin": subprocess.DEVNULL, **started})

    def number(self, file="Good.lean"):
        """The number and the count of files that a run in JSON says, or None and the run's output."""
        run = self.elab("--json", file)
        for line in run.stdout.splitlines():
            if '"leanforth-elab-rested-on"' in line:
                told = json.loads(line)
                return told["listSha256"], told["files"], told["filesOpened"]
        return None, run.stdout[-500:] + run.stderr[-500:]


def one_byte(path, old, new):
    """The file with one byte changed, a copy where it was a link."""
    data = path.read_bytes()
    assert len(old) == len(new) and data.count(old) >= 1, (path, old)
    path.unlink()
    path.write_bytes(data.replace(old, new, 1))


def verdicts(expect, tree, schemas):
    for file, (_, status, says) in VERDICTS.items():
        if file in CHANGE_THE_DISK:
            continue
        run = tree.elab(file)
        report = run.stdout.rpartition("---- LeanForth's report ----\n")[2]
        expect(f"{file}: status {status} ({run.returncode}), {says}",
               run.returncode == status and says in report and report.startswith(SAID))
        numbered = re.search(r"^rested on \d+ files(?:, and \d+ more that were opened while the file's code ran)?; SHA-256 of their list: [0-9a-f]{64}$", report, re.M)
        expect(f"{file}: a number unless it stopped", bool(numbered) == (file != "Exits.lean"))
        run = tree.elab("--json", file)
        lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
        lines = [line for line in lines if "severity" not in line]
        wrong = [line for line in lines if schemas["elab-report-0.1.schema.json"].errors(line)]
        last = next((line for line in lines if line.get("format") == "leanforth-elab-report"), {})
        expect(f"{file}: its JSON follows the schema and says final, status {status} {wrong[:2]}",
               lines and not wrong and last.get("final") is True and last.get("status") == status == run.returncode)
    plain = tree.elab("--json", "Good.lean", final=False)
    expect("a plain run says that it is no final one", '"final":false' in plain.stdout and "rested-on" not in plain.stdout)
    for args, says in {("--trust-imports", "Header.lean"): "a final run takes nothing on trust",
                       ("--times", "Good.lean"): "--times is not given with --final",
                       ("--free", "2", "Good.lean"): "usage:",
                       ("--rested-on", "Good.lean", "Good.lean"): "the run itself reads or writes the file 'Good.lean'",
                       ("--compare", "none.olean", "Good.lean"): "there is no file",
                       ("None.lean",): "no such file"}.items():
        run = tree.elab(*args)
        expect(f"{' '.join(args)}: status 4 ({run.returncode}), {says}",
               run.returncode == 4 and says in run.stdout + run.stderr and "accepted" not in run.stdout)
    run = tree.elab("--rested-on", "x", "Good.lean", final=False)
    expect("--rested-on without --final: status 4", run.returncode == 4 and not (tree.folder / "x").exists())
    expect("no file was written over", (tree.folder / "Good.lean").read_text() == VERDICTS["Good.lean"][0])
    run = tree.elab("--compare", "lib/M.olean", "M.lean")
    expect(f"--compare goes with --final: status 0 ({run.returncode})",
           run.returncode == 0 and "compared with M.olean" in run.stdout)
    # The judge goes on with the index that was made of what was read before: where a module lies is not asked again.
    _, status, says = VERDICTS["Shadows.lean"]
    run = tree.elab("Shadows.lean")
    expect(f"Shadows.lean: a module file that the file's code puts into an earlier folder is not looked at: status {run.returncode}",
           run.returncode == status and says in run.stdout and (tree.folder / EARLIER / "M.olean").exists())
    (tree.folder / EARLIER / "M.olean").unlink(missing_ok=True)
    _, status, says = VERDICTS["Spoils.lean"]
    run = tree.elab("Spoils.lean")
    expect(f"Spoils.lean: a module file that the file's code writes over was read before: status {run.returncode}",
           run.returncode == status and says in run.stdout and (tree.folder / "lib/M.olean").read_text() == "gone")


def written(into, data):
    """All of data into a pipe, or as much as its reader takes."""
    with contextlib.suppress(BrokenPipeError), os.fdopen(into, "wb") as pipe:
        pipe.write(data)


def handed(expect, tree):
    """What the caller of leanforth had open, a pipe here, is not there for a file's code; nor, in a list, the run's input."""
    (tree.folder / "Writes.lean").write_text(WRITES)
    (tree.folder / "writes").write_text("Writes.lean\nWrites.lean\n")
    for args, final, numbers in ((("Writes.lean",), True, [HANDED]), (("Writes.lean",), False, [HANDED]),
                                 (("--all", "writes", "--jobs", "2"), False, [0, HANDED])):
        for number in numbers:
            out, into = os.pipe()
            os.set_blocking(out, False)
            if number:
                os.dup2(out, number)
            run = tree.elab(*args, final=final, **({"pass_fds": [number]} if number else {"stdin": out}))
            try:
                came = os.read(out, 100)
            except BlockingIOError:
                came = b""
            for descriptor in {out, into, number} - {0}:
                os.close(descriptor)
            expect(f"{' '.join(args)}{', final' if final else ''}: descriptor {number} of the caller: status 0 ({run.returncode}), and nothing came into it {came}",
                   run.returncode == 0 and "accepted" in run.stdout and "tried" in run.stdout and not came)
    # One that a word of the command line names, as the shell does for <( COMMAND ), is there, and its text is read once.
    given = "theorem given : 1 + 1 = 2 := rfl\n"
    long = "-- " + "x" * 100000 + "\n" + given   # more than a pipe holds
    for way, text in ((way, text) for way in ("--no-kept", "--kept", "--final") for text in (given, long)):
        out, into = os.pipe()
        writer = threading.Thread(target=written, args=(into, text.encode()))
        writer.start()
        run = tree.elab(f"/dev/fd/{out}", way=way, pass_fds=[out])
        os.close(out)
        writer.join()
        expect(f"a Lean file of {len(text)} bytes named by a descriptor of the caller, {way}: status 0 ({run.returncode})",
               run.returncode == 0 and "given: accepted" in run.stdout)
    # A file whose own code writes another text over it: what is checked and reported is the text that was run.
    for way in ("--no-kept", "--kept", "--final"):
        (tree.folder / "Turns.lean").write_text('#eval IO.FS.writeFile "Turns.lean" "theorem turned : 1 = 2 := rfl"\n' + given)
        run = tree.elab("Turns.lean", way=way)
        expect(f"a file that writes over itself, {way}: status 0 ({run.returncode}), the first text's theorem",
               run.returncode == 0 and "given: accepted" in run.stdout and "turned" not in run.stdout
               and "turned" in (tree.folder / "Turns.lean").read_text())


def listed(expect, tree):
    """The list is one of sha256sum's, and its files are those that the run read."""
    (tree.folder / "Forges.lean").write_text(FORGES.replace("LIST", "forged"))
    for file, status in (("Good.lean", 0), ("Forges.lean", 6)):
        run = tree.elab("--rested-on", "forged", file)
        text = (tree.folder / "forged").read_bytes()
        said = re.search(r"rested on (\d+) files(?:, and (\d+) more that were opened while the file's code ran)?; "
                         r"SHA-256 of their list: ([0-9a-f]{64})", run.stdout)
        lines = text.decode().splitlines()
        parted = lines.index("# opened while the file's code ran, as its process says:")
        files, opened = (dict(reversed(line.split("  ", 1)) for line in part if not line.startswith("#"))
                         for part in (lines[:parted], lines[parted:]))
        expect(f"{file}: the number is that of the list, and its counts are right", said
               and hashlib.sha256(text).hexdigest() == said[3] and [len(files), len(opened)] == [int(said[1]), int(said[2] or 0)])
        expect(f"{file}: the list's head has the status {status} and the count",
               f"# status {status}" in lines[:parted] and f"# files {len(files)}" in lines[:parted]
               and lines[0] == "# leanforth-rested-on 0.1")
        forged = hashlib.sha256(FORGES.split('"')[3].encode().decode("unicode_escape").encode()).hexdigest()
        expect(f"{file}: what its code wrote is in the second part {opened.get('forged')}",
               opened.get("forged") == (forged if file == "Forges.lean" else None))
        files |= opened
        for name, home in ((file, tree.folder), ("init.seed", tree.folder / "seeds"), ("std.seed", tree.folder / "seeds"),
                           ("lean.seed", tree.folder / "seeds"), ("Init/Prelude.olean", pathlib.Path(tree.library)),
                           ("src/kernel/whnf.fs", ROOT), ("bin/leanforth", ROOT)):
            expect(f"{file}: {name} with its hash",
                   files.get(name) == hashlib.sha256((home / name).read_bytes()).hexdigest())
        expect(f"{file}: M.olean is there when the file imports it", ("M.olean" in files) == (file == "Good.lean"))
        expect(f"{file}: no name with a folder of this machine", not any(name.startswith("/") for name in files))
        check = subprocess.run(["sha256sum", "-c", "--quiet", "--ignore-missing", str(tree.folder / "forged")],
                               cwd=tree.library, capture_output=True, text=True)
        expect(f"{file}: sha256sum -c takes it: {check.stderr.strip()[:200]}", check.returncode == 0)


def streams(expect, tree):
    """--rested-on to what is no file is written there as it is; over a link to a file, nothing is."""
    run = tree.elab("--rested-on", "/dev/null", "Good.lean")
    expect(f"--rested-on /dev/null: status 0 ({run.returncode})", run.returncode == 0 and "SHA-256 of their list" in run.stdout)
    run = tree.elab("--rested-on", "/dev/stdout", "Good.lean")
    said = re.search(r"SHA-256 of their list: ([0-9a-f]{64})", run.stdout)
    text = run.stdout[run.stdout.find("# leanforth-rested-on"):]
    expect(f"--rested-on /dev/stdout, a pipe here: status 0 ({run.returncode}), the whole list", run.returncode == 0 and said
           and any(hashlib.sha256(text[:end].encode()).hexdigest() == said[1] for end in range(len(text) + 1) if text[:end].endswith("\n")))
    os.mkfifo(tree.folder / "pipe")
    with open(tree.folder / "came", "wb") as came, subprocess.Popen(["cat", tree.folder / "pipe"], stdout=came) as reader:
        run = tree.elab("--rested-on", "pipe", "Good.lean")
        if run.returncode:
            reader.kill()
    text = (tree.folder / "came").read_text()
    said = re.search(r"SHA-256 of their list: ([0-9a-f]{64})", run.stdout)
    expect(f"--rested-on a named pipe: status 0 ({run.returncode}), its reader has the whole list",
           run.returncode == 0 and said and hashlib.sha256(text.encode()).hexdigest() == said[1])
    (tree.folder / "empty").write_text("")
    (tree.folder / "a-link").symlink_to("empty")
    run = tree.elab("--rested-on", "a-link", "Good.lean")
    expect(f"--rested-on a link to an empty file: status 4 ({run.returncode}), nothing written",
           run.returncode == 4 and "there is another file" in run.stdout + run.stderr and not (tree.folder / "empty").read_text())


def opened(expect, tree):
    """(include_str wants a path with a folder, as in Lean.) A file that the Lean file's code reads decides the number, as do the files with the code of its imports."""
    tree.compiled("PD", PARTS)
    (tree.folder / "Reads.lean").write_text(READS)
    numbers = []
    for text in ("abc", "xyz"):
        (tree.folder / "t.txt").write_text(text)
        numbers.append(tree.number("./Reads.lean"))
    expect(f"another text of include_str gives another number, over as many files {numbers}",
           numbers[0][0] and numbers[1][0] and numbers[0][0] != numbers[1][0] and numbers[0][1:] == numbers[1][1:])
    tree.elab("--rested-on", "list", "./Reads.lean")
    lines = (tree.folder / "list").read_text().splitlines()
    for name, path in {"t.txt": tree.folder / "t.txt", "PD.ir": tree.folder / "lib/PD.ir",
                       "PD.olean.private": tree.folder / "lib/PD.olean.private"}.items():
        expect(f"{name} is in the list with its hash", f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {name}" in lines)


def number(expect, tree, options, away):
    listed(expect, tree)
    streams(expect, tree)
    opened(expect, tree)
    first = tree.number()
    expect(f"the same number again {first}", first[0] and first == tree.number())
    program = away / "another-leanforth"
    for part in ("bin", "scripts", "src"):
        shutil.copytree(ROOT / part, program / part, symlinks=True)
    other = Tree(away / "in" / "another place", options, program)
    expect("another folder and another copy of LeanForth give the same number", other.number() == first)
    changes = {   # each undone before the next
        "the file": (other.folder / "Good.lean", b"theorem good", b"theorem gooD"),
        "a module file": (other.folder / "lib/M.olean", b"nothing rests", b"nothing_rests"),
        "LeanForth's source": (program / "src/kernel/whnf.fs", b"\\ ", b"\\\t"),
        "a start script": (program / "scripts/leanforth-run.sh", b"# ", b"#\t"),
    }
    for what, (path, old, new) in changes.items():
        linked = os.readlink(path) if path.is_symlink() else None
        before, mode = path.read_bytes(), path.stat().st_mode
        one_byte(path, old, new)
        path.chmod(mode | 0o200)
        changed = other.number()
        expect(f"one byte of {what} changed gives another number, over as many files {changed}",
               changed[0] and changed[0] != first[0] and changed[1:] == first[1:])
        path.unlink()
        if linked:
            path.symlink_to(linked)
        else:
            path.write_bytes(before)
            path.chmod(mode)
    expect("all undone: the first number", other.number() == first)


def lists(expect, tree, schemas):
    tree.compiled("T1", "theorem tw : 1 + 1 = 2 := rfl\n")
    tree.compiled("T2", "axiom cheat : 1 + 1 = 2\ntheorem tw : 1 + 1 = 2 := cheat\n")
    (tree.folder / "Two.lean").write_text("import T1\nimport T2\ntheorem g : 1 + 1 = 2 := tw\n")
    run = tree.elab("Two.lean")
    expect(f"two proofs over different axioms: status 2 ({run.returncode}), and why",
           run.returncode == 2 and "prove one theorem over different axioms" in run.stdout
           and "accepted" not in run.stdout.replace(SAID, ""))
    # The same when the axiom stands only behind a constructor of the other type of a mutual block (H1 of that review).
    tree.compiled("SX", "def Box2 (_ : 1 + 1 = 2) : Type := Nat\naxiom sibling : 1 + 1 = 2\nmutual\n"
                        "inductive SC : Type\n  | a : SC\ninductive SD : Type\n  | b : Box2 sibling → SD\nend\n"
                        "theorem ts : 1 + 1 = 2 := (fun (_ : SC) => rfl) SC.a\n")
    tree.compiled("SY", "theorem ts : 1 + 1 = 2 := rfl\n")
    (tree.folder / "Sibling.lean").write_text("import SX\nimport SY\ntheorem g : 1 + 1 = 2 := ts\n")
    run = tree.elab("Sibling.lean")
    expect(f"an axiom behind a sibling's constructor: status 2 ({run.returncode}), and why",
           run.returncode == 2 and "prove one theorem over different axioms" in run.stdout)
    # A module that can be in no view hides from the question what the file reaches: E1 of the review of ADR 0029. (The index that the
    # first process made refuses the module whole, whatever the file uses of it.)
    tree.compiled("PD", PARTS)
    data = bytearray((tree.folder / "lib/PD.olean").read_bytes())
    expect("PD.olean is as the pinned Lean writes it", len(data) == PARTS_SIZE and data[PARTS_BYTE] == 0)
    data[PARTS_BYTE] = 1
    (tree.folder / "lib/PD.olean").write_bytes(data)
    (tree.folder / "Hidden.lean").write_text("import T2\nimport T1\nimport PD\ntheorem u : 1 + 1 = 2 := tw\n")
    run = tree.elab("Hidden.lean")
    expect(f"a module whose parts disagree beside two proofs: status 2 ({run.returncode}), and why",
           run.returncode == 2 and "is not in this run's index, or its parts differ" in run.stdout
           and "accepted" not in run.stdout.replace(SAID, ""))
    asked = {"Good.lean": 0, "Sorry.lean": 6, "Wrong.lean": 1, "Exits.lean": 2, "Two.lean": 2, "Hidden.lean": 2}
    (tree.folder / "list").write_text("".join(f"{file}\n" for file in asked))
    run = tree.elab("--all", "list", "--json", "--jobs", "2")
    lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
    wrong = [line for line in lines if schemas["elab-all-0.1.schema.json"].errors(line)]
    wrong += [part for line in lines for part in line.get("report", []) if schemas["elab-report-0.1.schema.json"].errors(part)]
    expect(f"--all --final: the lines follow the schemas {wrong[:2]}", lines and not wrong)
    told = {line["file"]: line for line in lines if "file" in line}
    expect("each file with the status that it has alone", {file: line["status"] for file, line in told.items()} == asked)
    expect("each by a process of its own", all(line["way"] == "with-file" for line in told.values()))
    rested = {file: [part["listSha256"] for part in line["report"] if part.get("format") == "leanforth-elab-rested-on"]
              for file, line in told.items()}
    expect(f"Good.lean with the number that it has alone {rested}", rested.get("Good.lean") == [tree.number()[0]])
    expect("the last line says final", lines and lines[-1].get("final") is True)
    run = tree.elab("--all", "list")
    expect(f"as text: it says final, status {run.returncode}", SAID in run.stdout and run.returncode == lines[-1]["status"] == 1)


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))   # (as elab_all.py)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--part", choices=("verdicts", "number", "lists"), help="this part alone; without it all three")
    options = parser.parse_args()
    options.lean = str(pathlib.Path(options.lean).resolve())
    schemas = {name: schema_subset.Validator(json.loads((ROOT / "schemas" / name).read_text()))
               for name in ("elab-all-0.1.schema.json", "elab-report-0.1.schema.json")}
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        parts = {"verdicts": lambda tree: (handed(expect, tree), verdicts(expect, tree, schemas)),
                 "number": lambda tree: number(expect, tree, options, folder / "away"),
                 "lists": lambda tree: lists(expect, tree, schemas)}
        for part in [options.part] if options.part else parts:
            parts[part](Tree(folder / part, options))
    print(f"elab_final: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
