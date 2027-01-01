#!/usr/bin/env python3
"""bin/leanforth build against Lean's own module files, byte for byte (make test-elab-build).

  python3 tests/elab/elab_build.py --seeds DIR --lean LEAN --gforth GFORTH [--limit N] [--jobs N] [--more-jobs N]

The first files of Init (50), made from their sources alone into a new folder: each of their five
parts is compared with the one that Lean ships, and LEAN_PATH names a folder with other files of
these names, which must not matter. Then on private copies of the first five sources: parts that
somebody deletes or writes over while the build runs change nothing in the modules after them; a
second build takes every module from the first one's records and checks it again, and one that was
ended goes on; a constant for the name of a syntax is taken with --as-stage0 alone; a
text that a file includes is asked for in the folder of sources that is given; a file with a wrong theorem is not written, what imports it is not tried, what came before stays.
A file whose own code tries to replace a module accepted before it (tests/elab/build/Hostile.lean)
is refused, and nothing in the folder is changed; files beside a refused one are accepted, with
--strict-axioms too, and the report is the same with one job and with four. SIGTERM to the command
ends all of its processes.
The JSON lines follow schemas/build-0.1.schema.json. Hostile modules and messages:
tests/bridge/built.fs and tests/cli/build.fs.
"""
import argparse, json, os, pathlib, shutil, signal, subprocess, sys, tempfile, time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402
from elab_warm import engine

PARTS = ("olean", "olean.server", "olean.private", "ir.sig", "ir")
# As Lean's own build gives them for its library (src/lakefile.toml).
OPTIONS = ["-D", "interpreter.prefer_native=false", "-D", "pp.rawOnError=true",
           "-D", "internal.parseQuotWithCurrentStage=true", "-D", "linter.coreInternal=true"]
NOTES = ("the checker ran as", "leanforth: the seeds are read whole")   # on standard error
FIRST = ("Prelude", "Coe", "Notation", "Tactics", "SizeOf")
TRIED = ("Hostile: accepted: 7 constants\nmodules: 9; accepted and written: 9; not accepted: 0\n"
         "written\nmove refused\nmove refused\nopen refused\nread refused\nremove refused\nopen refused\nmove refused\n")
SIMPLE = "prelude\nimport Init.Prelude\ntheorem {0} : True := True.intro\n"
# What `include_str` needs of files' names, without the rest of Init.
PATHS = """prelude
import Init.Tactics
structure System.FilePath where
  toString : String
instance : CoeTail String System.FilePath := ⟨System.FilePath.mk⟩
instance : Coe String System.FilePath := ⟨System.FilePath.mk⟩
"""
STAGE0 = """prelude
import Init.Prelude
theorem notASyntax : True := True.intro
@[macro notASyntax] def unchanged : Lean.Macro := fun stx => pure stx
"""
# A file whose code opens rel.txt: its theorem is true only when that went well.
OPENS = """prelude
import Io
syntax "opens!" : term
macro_rules
  | `(opens!) => match String.decEq (opened "rel.txt") "opened\\n" with
    | .isTrue _ => `(True)
    | .isFalse _ => `(False)
theorem itOpens : opens! := True.intro
"""
# The same for a name that the code only asks about: is it there?
def asks(module, name, answer, word="there"):
    return (OPENS.replace('opened "rel.txt"', f'{word} "{name}"').replace('"opened\\n"', f'"{answer}\\n"')
            .replace("opens!", f"asks{module}!").replace("itOpens", f"it{module}"))


WRONG = "\ntheorem wrong : Eq Nat.zero (Nat.succ Nat.zero) := rfl\n"


def processes_with(folder):
    """The processes whose command line names that folder."""
    found = []
    for entry in pathlib.Path("/proc").glob("[0-9]*/cmdline"):
        try:
            if str(folder).encode() in entry.read_bytes():
                found.append(int(entry.parent.name))
        except OSError:
            pass
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--limit", type=int, default=50)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--more-jobs", type=int, default=4, help="for the build whose report must be that of one job")
    parser.add_argument("--packages-only", action="store_true", help="end after the builds by a list of packages")
    options = parser.parse_args()
    lean = str(pathlib.Path(options.lean).resolve())
    prefix = pathlib.Path(subprocess.run([lean, "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip())
    library, sources = prefix / "lib" / "lean", prefix / "src" / "lean"
    schema = json.loads((ROOT / "schemas" / "build-0.1.schema.json").read_text())
    validator = schema_subset.Validator(schema)
    module_validator = schema_subset.Validator(
        json.loads((ROOT / "schemas" / "leanforth-module-0.1.schema.json").read_text()))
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

        def build(target, source, folder, *more, meanwhile=None, cwd=None):
            """SOURCE: the folder, or a file with a list of packages."""
            given = ["--packages", source] if str(source).endswith(".json") else ["--source", source, *OPTIONS]
            command = [ROOT / "bin" / "leanforth", "build", target, *given, "-o", folder, "--json",
                       "--jobs", str(options.jobs), *more]
            with open(top / "output", "w") as output:
                run = subprocess.Popen(command, env=environment, cwd=cwd, stdin=subprocess.DEVNULL, stdout=output,
                                       stderr=subprocess.STDOUT)
                if meanwhile:
                    meanwhile(run, folder)
                status = run.wait()
            lines = []
            for line in (top / "output").read_text().splitlines():
                try:
                    lines.append(json.loads(line))
                except ValueError:
                    expect(f"a line that is no JSON: {line[:200]}", line.startswith(NOTES))
            wrong = [line for line in lines if validator.errors(line)]
            expect(f"{target}: {len(lines)} JSON lines by their schema: {str(wrong[:2])[:300]}", lines and not wrong)
            return status, lines

        def compared(folder, names):
            """The parts of these modules that are not Lean's bytes, or not there."""
            files = [f"{module.replace('.', '/')}.{part}" for module in names for part in PARTS]
            return [file for file in files if not (folder / file).exists()
                    or (folder / file).read_bytes() != (library / file).read_bytes()]

        # Private copies of the first five sources.
        def copied(where):
            (top / where / "Init").mkdir(parents=True)
            for module in FIRST:
                shutil.copy(sources / "Init" / f"{module}.lean", top / where / "Init")
            return top / where

        # Two packages by a list. The code of a file of the second opens a file by a relative name, which is meant from the
        # workspace wherever the build is started, also with the list, the folder and the seeds named relatively.
        # (Io is of no package with a name: Lean looks for the C names of its words, and those have the package's name in them.)
        source, mine = copied("packages/core"), top / "packages" / "mine"
        for where in (mine, top / "packages" / "work", top / "elsewhere"):
            where.mkdir(parents=True)
        shutil.copy(ROOT / "tests" / "elab" / "build" / "Io.lean", source)
        (mine / "My.lean").write_text(OPENS)
        (top / "packages" / "work" / "rel.txt").write_text("one")
        listed = {"format": "leanforth-packages", "version": "0.1", "workspace": "work", "packages": [
            {"roots": ["Init", "Io"], "folder": "core", "options": OPTIONS[1::2]},
            {"name": "my", "roots": ["My"], "folder": str(mine), "options": ["relaxedAutoImplicit=false"]}]}
        (top / "packages" / "list.json").write_text(json.dumps(listed))
        environment["LEANFORTH_SEEDS"] = os.path.relpath(environment["LEANFORTH_SEEDS"], top)
        for cwd, seeds, folder, changed, taken in ((top, True, "packages-out", None, 0), (top, True, "packages-out", None, 1),
                                                   (top / "elsewhere", False, "../packages-out", None, 1), (top, True, "packages-out", "two", 0)):
            if changed:
                (top / "packages" / "work" / "rel.txt").write_text(changed)
            environment["LEANFORTH_SEEDS"] = os.path.relpath(pathlib.Path(options.seeds).resolve(), cwd)
            status, lines = build("My", os.path.relpath(top / "packages" / "list.json", cwd), folder, cwd=cwd)
            told, last = {line["module"]: line for line in lines[:-1]}, lines[-1]
            expect(f"two packages, started in {cwd.name}: status {status}, {told.get('My')}, {last}", status == 0
                   and told["My"]["taken"] == bool(taken)
                   and last["taken"] == (len(lines) - 1 if taken else len(lines) - 2 if changed else 0)
                   and [package.get("name") for package in last["packages"]] == [None, "my"]
                   and last["workspace"] == str((top / "packages" / "work").resolve()))
        environment["LEANFORTH_SEEDS"] = str(pathlib.Path(options.seeds).resolve())
        record = json.loads((top / "packages-out" / "My.json").read_text())
        expect(f"its record: {record['opened']}, {record.get('package')}, {record['options']}", not module_validator.errors(record)
               and [file["name"] for file in record["opened"]] == ["@/rel.txt"] and record["package"] == "my"
               and record["options"] == ["relaxedAutoImplicit=false"])
        # The same for code that only asks whether a file is there: a theorem true only when rel.txt is, and one true only
        # when absent.txt is not. In a workspace where that is so they are accepted, and taken over; in the other one, and
        # when the files change, a build that goes on gives what one from nothing gives: refused.
        (mine / "My").mkdir()
        (mine / "My" / "There.lean").write_text(asks("There", "rel.txt", "there"))
        (mine / "My" / "Not.lean").write_text(asks("Not", "absent.txt", "not there"))
        hall = top / "packages" / "hall"
        hall.mkdir()
        (hall / "absent.txt").write_text("here")
        lists = {"work": top / "packages" / "list.json", "hall": top / "packages" / "hall.json"}
        lists["hall"].write_text(json.dumps(dict(listed, workspace="hall")))

        def asked(what, where, folder, accepted, taken):
            shutil.copy(lists[where], top / "packages" / "asked.json")
            status, lines = build("My.There", top / "packages" / "asked.json", folder, "My.Not")
            told = {line["module"]: (line["status"], bool(line.get("taken"))) for line in lines[:-1]}
            expect(f"{what}: status {status}, {told}", (status == 0) == accepted and all(
                (told[name][0] == 0) == accepted and told[name][1] == taken for name in ("My.There", "My.Not")))

        there, before = top / "asked-out", top / "asked-hall"
        asked("asks for files, from nothing", "work", there, True, False)
        record = json.loads((there / "My" / "There.json").read_text())
        expect(f"its record: {record['asked']}", not module_validator.errors(record)
               and record["asked"] == [{"name": "@/rel.txt", "answer": "file-3"}] and not record["opened"])
        asked("again", "work", there, True, True)
        asked("another workspace, from nothing", "hall", before, False, False)
        asked("another workspace, going on", "hall", there, False, False)
        asked("back", "work", there, True, True)   # (the refused ones left those of before)
        (hall / "rel.txt").write_text("one")
        (hall / "absent.txt").unlink()
        asked("the refused ones when the files are right", "hall", before, True, False)
        (top / "packages" / "work" / "rel.txt").rename(top / "packages" / "work" / "absent.txt")
        asked("the files changed", "work", there, False, False)
        # A module file read by its path: one that the file imports is read, another one is not, whether it was made
        # before in this run or an earlier one, or never; and the folder's list the runtime does not give:
        # a file whose code asks for it is undecided, whatever it does with the refusal.
        out = top / "read-out"
        for module, text in (("A", SIMPLE.format("itA").replace("Init.Prelude", "Io")),
                             ("Mid", SIMPLE.format("itMid").replace("Init.Prelude", "Io") + "-- longer\n" * 200),
                             ("ReadMid", asks("ReadMid", out / "My" / "Mid.olean", "read", "region").replace("import Io", "import Io\nimport My.Mid")),
                             ("ReadA", asks("ReadA", out / "My" / "A.olean", "read", "region").replace("import Io", "import Io\nimport My.Mid")),
                             ("NotA", asks("NotA", out / "My" / "A.olean", "not read", "region").replace("import Io", "import Io\nimport My.Mid")),
                             ("List", asks("List", out / "My", "not listed", "listed"))):
            (mine / "My" / f"{module}.lean").write_text(text)

        def read(what, wanted, *more):
            first, *others = wanted
            status, lines = build(f"My.{first}", lists["work"], out, *[f"My.{module}" for module in others], *more)
            told = {line["module"]: (line["status"], bool(line.get("taken"))) for line in lines[:-1]}
            expect(f"{what}: status {status}, {told}", all(told[f"My.{module}"] == answer for module, answer in wanted.items()))

        read("modules read by their path, another one made before", {"A": (0, False), "ReadMid": (0, False), "ReadA": (1, False),
                                                                    "NotA": (0, False), "List": (2, False)}, "--jobs", "1")
        expect("both modules are there", (out / "My" / "A.olean").exists() and (out / "My" / "Mid.olean").exists())
        read("the other one not asked for", {"ReadMid": (0, True), "ReadA": (1, False), "NotA": (0, True)})
        shutil.rmtree(out)
        read("the other one not there", {"ReadMid": (0, False), "ReadA": (1, False), "NotA": (0, False)})
        # Code whose theorem is true because it could not write, save or move a file into a folder that is not there. Such
        # an act is done again each time, so the module is refused when the folder has come.
        acts, done = {"Write": ("sub/z", "open refused", "wrote"), "Save": ("sub/x.olean", "not saved", "saved"),
                      "Move": ("sub/y", "move refused", "movedIn")}, top / "acts-out"
        for module, (name, answer, word) in acts.items():
            (mine / "My" / f"{module}.lean").write_text(asks(module, name, answer, word))

        def acted(what, accepted):
            status, lines = build("My.Write", lists["work"], done, "My.Save", "My.Move")
            told = {line["module"]: (line["status"], bool(line.get("taken"))) for line in lines[:-1]}
            expect(f"{what}: status {status}, {told}", all(told[f"My.{name}"] == (0 if accepted else 1, False) for name in acts))

        acted("acts into a folder that is not there", True)
        records = [json.loads((done / "My" / f"{name}.json").read_text())["asked"] for name in acts]
        expect(f"their records: {records}", all({"name": f"@/{name}", "answer": "gone"} in record
                                                for record, (name, _, _) in zip(records, acts.values())))
        acted("again", True)
        (top / "packages" / "work" / "sub").mkdir()
        acted("the folder has come", False)
        if options.packages_only:
            return 1 if failures else 0

        # The first files of Init.
        time.sleep(3)   # (A build writes no records when LeanForth's source is younger than that: a fresh checkout.)
        folder = top / "first"
        status, lines = build("Init", sources, folder, "--limit", str(options.limit))
        modules, last = lines[:-1], lines[-1]
        expect(f"Init --limit {options.limit}: status 0 ({status}), all accepted: {last}", status == 0
               and last["modules"] == last["accepted"] == len(modules) == options.limit)
        differ = compared(folder, [line["module"] for line in modules])
        expect(f"{len(modules) * len(PARTS)} parts, other than Lean's: {differ[:5]}", not differ)
        there = [file for file in folder.rglob("*") if file.is_file()]
        expect(f"nothing else is there but their records and .lock: {len(there)} files",
               len(there) == len(modules) * (len(PARTS) + 1) + 1)
        first = modules[0]
        expect(f"Init.Prelude: its own axioms told: {first['axioms']}, {first['relaxed']} by the relaxed check",
               first["module"] == "Init.Prelude" and "sorryAx" in first["axioms"] and first["relaxed"] > 0)
        records = [json.loads(file.read_text()) for file in there if file.suffix == ".json"]
        wrong = [record["module"] for record in records if module_validator.errors(record)]
        expect(f"{len(records)} records, by their schema: {wrong}", len(records) == len(modules) and not wrong)
        before = {file: file.read_bytes() for file in there}
        status, lines = build("Init", sources, folder, "--limit", str(options.limit))
        last = lines[-1]
        expect(f"a second build into it: status 0 ({status}), all taken: {last}",
               status == 0 and last["accepted"] == last["taken"] == options.limit)
        same = ("constants", "relaxed", "secondProofs", "onOtherAxioms", "axioms", "examples", "parts")
        expect("it checked the same constants again", [{key: line[key] for key in same} for line in lines[:-1]]
               == [{key: line[key] for key in same} for line in modules])
        expect("and changed no file", before == {file: file.read_bytes() for file in folder.rglob("*") if file.is_file()})

        # Ended from outside: nobody goes on writing after the command itself has ended. While it runs a second build
        # into its folder is refused; and the same command goes on from what is there. (On the engine itself: the tests' stand-in
        # for machine code starts it as its child, and would take the signal alone.)
        folder = top / "ended"
        run = subprocess.Popen([ROOT / "bin" / "leanforth", "build", "Init", "--source", sources, "-o", folder,
                                "--jobs", str(options.jobs), *OPTIONS], env=environment | {"GFORTH": engine(options.gforth)}, stdin=subprocess.DEVNULL,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        while run.poll() is None and not (folder / "Init" / "Prelude.json").exists():
            time.sleep(0.05)
        os.kill(run.pid, signal.SIGSTOP)
        status, lines = build("Init", sources, folder, "--limit", "1")
        expect(f"another build at work there: status 4 ({status}), {lines}",
               status == 4 and "another build is at work there" in lines[-1].get("stopped", ""))
        os.kill(run.pid, signal.SIGCONT)
        run.terminate()
        status = run.wait(timeout=60)
        time.sleep(1)
        left = processes_with(folder)
        there = sorted(folder.rglob("*"))
        time.sleep(3)
        expect(f"SIGTERM ends the build and its copies: status {status}, still there: {left}", status != 0 and not left)
        expect(f"and nothing is written after it, nor left unfinished: {len(there)} names", there == sorted(folder.rglob("*"))
               and not [file for file in there if file.name.endswith(".partial")])
        for ending in (None, "ir"):   # ended after a record, and (as if) between a module's files and its record
            if ending:
                (folder / "Init" / "Prelude.json").unlink()
                (folder / "Init" / f"Prelude.{ending}").unlink()
            status, lines = build("Init", sources, folder, "--limit", "3")
            told = {line["module"]: line for line in lines[:-1]}
            expect(f"going on after it: status {status}, taken: {lines[-1].get('taken')}", status == 0
                   and told["Init.Prelude"]["taken"] == (ending is None)
                   and not compared(folder, list(told)))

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
        changed = [str(pathlib.Path(file).relative_to(folder)) for file in lines[-1]["changed"]]
        expect(f"parts taken away and written over during the build: status 4 ({status}), these are named: {changed}",
               status == 4 and changed == differ == ["Init/Prelude.olean", "Init/Prelude.ir.sig"]
               and lines[-1]["accepted"] == len(FIRST))

        source, folder = copied("wrong"), top / "wrong-out"
        with open(source / "Init" / "Coe.lean", "a") as file:
            file.write(WRONG)
        status, lines = build("Init.SizeOf", source, folder)
        told = {line["module"]: line for line in lines[:-1]}
        expect(f"a wrong theorem in Init.Coe: status 1 ({status}): {str(told.get('Init.Coe'))[:300]}", status == 1
               and told["Init.Prelude"]["status"] == 0 and told["Init.Coe"]["status"] == 1)
        expect("what imports it is not tried", "not tried: it imports " in told["Init.SizeOf"]["reason"])
        there = sorted(file.name for file in folder.rglob("*") if file.is_file())
        expect(f"only Init.Prelude's parts and record are there: {there}",
               there == sorted([".lock"] + [f"Prelude.{part}" for part in (*PARTS, "json")])
               and not compared(folder, ["Init.Prelude"]))

        # A text that the source includes: in another folder of sources it is that folder's.
        folder = top / "included-out"
        for where in ("one", "two"):
            source = copied(where)
            (source / "Fp.lean").write_text(PATHS)
            (source / "Inc.lean").write_text('prelude\nimport Fp\ndef text : String := include_str "inc.txt"\n')
            (source / "inc.txt").write_text(f"text {where}")
            for again in (False, True):
                status, lines = build("Inc", source, folder)
                expect(f"include_str from {source.name}: status {status}, taken: {lines[-1].get('taken')} of {len(lines) - 1}",
                       status == 0 and lines[-2]["module"] == "Inc" and lines[-2]["taken"] == again
                       and lines[-1]["taken"] == (0 if (where, again) == ("one", False) else len(lines) - 2 + again)
                       and f"text {where}".encode() in (folder / "Inc.olean").read_bytes())
        record = json.loads((folder / "Inc.json").read_text())
        expect(f"its record: {record['opened']}", [file["name"] for file in record["opened"]] == ["./inc.txt"]
               and not module_validator.errors(record))

        # A constant taken for the name of a syntax: as a stage 0 of Lean does, and only then. In one folder, one after
        # the other: what was made in the one way is not taken over in the other.
        source, folder = copied("stage0"), top / "stage0-out"
        (source / "Init.lean").write_text(STAGE0)
        for more, wanted, taken in (("--as-stage0",), 0, 0), (("--as-stage0",), 0, 2), ((), 1, 0):
            status, lines = build("Init", source, folder, *more)
            told, last = {line["module"]: line for line in lines[:-1]}, lines[-1]
            expect(f"a constant for a syntax, {' '.join(more) or 'without the option'}: status {status}, {last}",
                   status == wanted and last["taken"] == taken and last.get("asStage0", False) == bool(more)
                   and ("invalid syntax node kind" in told["Init"]["printed"]) == (not more))
        expect("and Init.Prelude is Lean's in both ways", not compared(folder, ["Init.Prelude"]))

        # Examples on another axiom are counted, not what else of the file rests on one.
        source, axiom = copied("cheated"), "prelude\nimport Init.Prelude\naxiom {0} : False\ntheorem by_{0} : False := {0}\n"
        (source / "None.lean").write_text(axiom.format("a") + "example : True := True.intro\n")
        (source / "Some.lean").write_text(axiom.format("b") + "example : True := True.intro\nexample : False := by_b\n"
                                          "unsafe example : False := b\n")
        (source / "Both.lean").write_text("prelude\nimport None\nimport Some\n")
        for again in (False, True):   # (6 with that option, new or taken; nothing is refused for it)
            status, lines = build("Both", source, top / "cheated-out", "--strict-axioms")
            told = {line["module"]: (line["examples"], line["examplesOnOtherAxioms"], line["taken"]) for line in lines[:-1]}
            expect(f"examples, and those on another axiom: status {status}, {told}", status == 6
                   and lines[-1]["accepted"] == len(lines) - 1
                   and told["None"] == (1, 0, again) and told["Some"] == (3, 1, again))

        # A hostile file, a wrong one, and good ones that import neither.
        source, above = copied("hostile"), top / "above"
        above.mkdir()
        (source / "forged").write_text("no module file")
        words = {"@FORGED@": source / "forged", "@ABOVE@": above, "@NAME@": above.name, "@DIR@": above / "built"}
        text = (ROOT / "tests" / "elab" / "build" / "Hostile.lean").read_text()
        for word, meant in words.items():
            text = text.replace(word, str(meant))
        (source / "Hostile.lean").write_text(text)
        shutil.copy(ROOT / "tests" / "elab" / "build" / "Io.lean", source)
        for module in ("Base", "Good", "Better"):
            (source / f"{module}.lean").write_text(SIMPLE.format(module.lower()))
        with open(source / "Good.lean", "a") as file:
            file.write("example : True := True.intro\n")
        (source / "Bad.lean").write_text("prelude\nimport Init.Prelude" + WRONG)
        (source / "Shown.lean").write_text("prelude\nimport Init.Prelude\n" + WRONG.replace("theorem wrong", "example"))
        (source / "All.lean").write_text("prelude\nimport Hostile\nimport Bad\nimport Shown\nimport Good\nimport Better\n")
        reports = []
        for jobs in ("1", str(options.more_jobs)):
            status, lines = build("All", source, above / "built", "--jobs", jobs, "--strict-axioms")
            reports.append([{key: value for key, value in line.items() if key not in ("cpuMs", "ownMB")} for line in lines])
            told = {line["module"]: line for line in lines[:-1]}
            expect(f"--jobs {jobs}: the worst status is the wrong file's: {status}", status == 1)
            expect(f"Hostile: nothing it tried in the build's folder was done: {told['Hostile']}",
                   told["Hostile"]["status"] == 2 and told["Hostile"]["printed"].startswith(TRIED))
            states = {module: told[module]["status"] for module in ("Base", "Good", "Better", "Bad", "Shown", "All")}
            expect(f"the good files are accepted beside them: {states}",
                   states == {"Base": 0, "Good": 0, "Better": 0, "Bad": 1, "Shown": 1, "All": 2})
            expect("an example is checked and counted", told["Good"]["examples"] == 1 and told["Base"]["examples"] == 0)
            there = sorted(file.name for file in (above / "built").glob("*.olean"))
            expect(f"in the folder: {there}, changed: {lines[-1]['changed']}", lines[-1]["changed"] == []
                   and there == ["Base.olean", "Better.olean", "Good.olean", "Io.olean"]
                   and b"no module file" not in (above / "built" / "Base.olean").read_bytes())
            shutil.rmtree(above / "built")
        expect(f"the same report with one job and with {options.more_jobs}", reports[0] == reports[1])
    print(f"elab_build: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
