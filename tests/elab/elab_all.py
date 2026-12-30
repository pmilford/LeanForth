#!/usr/bin/env python3
"""bin/leanforth elab --all, both ways, over small files (make test-elab-all).

  python3 tests/elab/elab_all.py --seeds DIR --lean LEAN --gforth GFORTH [--part proofs|answers|rest]

One list with files that pass, one with a wrong proof, one that ends its process, one that
never ends, one that is missing, one that imports another's module, and files beside their own and
an altered module file of pinned Lean (--compare-all). Files over two proofs of one theorem too, files
that ask the kernel what it answers otherwise than Lean's, one that writes a made-up end into the run's output
(scripts/survey_one_run.py must not take it), and Ctrl-C while files sleep. The run where the files share a process
that read the modules, and the one where each has a process of its own (--separate), must give each file the
status it should have, and the same lines, axioms, constants and comparisons. Every line is
checked by its schema.
"""
import argparse, json, os, pathlib, re, resource, shutil, signal, subprocess, sys, tempfile, time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
sys.path.insert(0, str(ROOT / "tests" / "elab"))
sys.path.insert(0, str(ROOT / "scripts"))
import schema_subset  # noqa: E402
import survey_one_run  # noqa: E402
from elab_compare import TEXT  # noqa: E402

LIMIT = 45     # seconds, of the process of a file that never ends
AMPLE = 900    # of the others: on a busy machine the seeds alone take 40 s, and no verdict may hang on that
# The file, its text (None: no such file), its status. The wrong one first: no status may stay
# for the files after it.
FILES = [
    ("Wrong.lean", "theorem fine : True := trivial\ntheorem wrong : 1 = 2 := rfl\n", 1),
    ("Good.lean", "theorem good (n : Nat) : n + 0 = n := rfl\n#print axioms good\n"
                  "theorem em' (p : Prop) : p ∨ ¬p := Classical.em p\n", 0),
    ("Sorry.lean", "theorem open' : 1 = 1 := by sorry\n", 0),
    ("Exits.lean", "theorem before : True := trivial\n#eval (IO.Process.exit 0 : IO Unit)\n", 2),
    ("Missing.lean", None, 4),
    ("NoImport.lean", "import Nowhere\ntheorem t : True := trivial\n", 1),
    ("Header.lean", "module\npublic theorem shown (a b : Nat) (h : a = b) : b = a := h.symm\n", 0),
    # Lean takes it; LeanForth does not build the recursors of a type that is there twice but for metadata.
    ("Marked.lean", "set_option genSizeOf false in\ninductive U where | mk (a : List U) (b : List (@& U))\n"
                    "theorem beside : True := trivial\n", 2),
    ("M.lean", TEXT, 0),
    ("N.lean", TEXT, 7),
    ("Uses.lean", "import M\ntheorem uses : imp 1 2 = 3 := rfl\ntheorem same_ack : ack = ack := rfl\n", 0),
    # The twelfth: from so many on all of Lean's code is compiled before the copies are made.
    ("Twelfth.lean", "theorem twelfth (p q : Prop) (h : p ∧ q) : q ∧ p := by\n  exact ⟨h.2, h.1⟩\n", 0),
]
# Questions to the kernel over an empty Environment: one whose type can have, in Lean, the names of an equal
# function (status 2: checked again, and the line stays), and one with a function whose type must be reduced,
# where Lean's cache can lend names (a line, status 0: answered over the library).
ASKS = """import Lean.Environment
open Lean
def B : Expr := .sort .zero
def idf (n : Name) : Expr := .lam n B (.bvar 0) .default
def ask (e : Expr) : IO Unit := do
  match Kernel.check (← mkEmptyEnvironment) {} e with
  | .ok (.forallE n _ _ _) => IO.println n
  | _ => IO.println "no function's type"
#eval ask (EXPRESSION)
theorem beside : True := trivial
"""
TOLD = [   # the file, what it asks, its status, the verdict in its line, whether it is checked again
    ("Told.lean", ".app (.lam `h (.forallE `x B B .default) (idf `second) .default) (idf `first)", 2,
     "not supported yet by LeanForth", True),
    ("Bare.lean", ".lam `h B (.lam `g (.app (.lam `u (.sort (.succ .zero)) (.forallE `v B B .default) .default) B) "
     "(.app (.bvar 0) (.bvar 1)) .default) .default", 0, "answered without binder names", False),
]
# Two that sleep until Ctrl-C, one of them in tasks.
SLEEPS = {
    "Sleeps.lean": '#eval show IO Unit from do\n  IO.FS.writeFile "asleep" ""\n  IO.sleep 600000\n',
    "Tasks.lean": '#eval show IO Unit from do\n  let t ← IO.asTask (IO.sleep 600000)\n'
                  '  let u ← IO.asTask (do IO.FS.writeFile "asleep" ""; IO.sleep 500000)\n'
                  '  discard <| IO.wait t\n  discard <| IO.wait u\n',
}
SPINS = ("Spins.lean", "partial def spin (n : Nat) : IO Unit := spin (n + 1)\n#eval spin 0\n", 3)
# Files whose code makes a module file and spoils one, then a file over each; one that writes over its
# own source, and one over the next file's (each names one file of this test's folder).
ATTACKS = [
    ("Makes.lean", '#eval show IO Unit from do\n'
                   '  IO.FS.writeBinFile "built/Late.olean" (← IO.FS.readBinFile "built/M.olean")\n'),
    ("Spoils.lean", '#eval IO.FS.writeFile "built/M.olean" "no module"\n'),
    ("Uses.lean", next(text for file, text, _ in FILES if file == "Uses.lean")),
    ("Late.lean", "import Late\ntheorem late : imp 1 2 = 3 := rfl\n"),
    ("Own.lean", '#eval IO.FS.writeFile "Own.lean" "module\\nimport Nowhere\\n"\ntheorem own : True := trivial\n'),
    ("Over.lean", '#eval IO.FS.writeFile "Next.lean" "theorem wrong : 1 = 2 := rfl\\n"\n'),
    ("Next.lean", "theorem next : True := trivial\n"),
]
# One that writes over a seed, a copy in this test's folder, before most of Lean's code was needed.
SPOILS_SEED = ('#eval IO.FS.writeFile "seeds/lean.seed" "gone"\n'
               'theorem after (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega\n')
# One theorem with two proofs, one of them an axiom; files that import both in each order, without and with
# a `module` header. Lean's environment has the proof read last; its `#print axioms` tells of the first.
PROOFS = {
    "T1": "theorem tw : 1 + 1 = 2 := rfl\n",
    "T2": "axiom cheat : 1 + 1 = 2\ntheorem tw : 1 + 1 = 2 := cheat\n",
    "TM1": "module\npublic theorem tw : 1 + 1 = 2 := rfl\n",
    "TM2": "module\npublic axiom cheat : 1 + 1 = 2\npublic theorem tw : 1 + 1 = 2 := cheat\n",
    "T3": "theorem same : 1 + 1 = 2 := rfl\n",
    "T4": "theorem same : 1 + 1 = 2 := id rfl\n",
    "MX": "module\nimport TM2\nimport TM1\npublic theorem tx : 1 + 1 = 2 := tw\n",
    "V2": "module\nimport TM1\npublic theorem ty : 1 + 1 = 2 := tw\n",
    "V1": "module\nimport TM2\npublic import V2\npublic theorem tv : 1 + 1 = 2 := tw\n",
}
OVER_BOTH = {   # the file: its header, the axioms of the proof that it rests on, those that Lean prints
    "G12.lean": ("import T1\nimport T2\n", ["cheat"], "does not depend on any axioms"),
    "G21.lean": ("import T2\nimport T1\n", [], "depends on axioms: [cheat]"),
    "H12.lean": ("module\nimport TM1\nimport TM2\n", ["cheat"], "does not depend on any axioms"),
    "H21.lean": ("module\nimport TM2\nimport TM1\n", [], "depends on axioms: [cheat]"),
    # One of the two proofs only behind an import that Lean leaves out (re-check of 2026-12-24, R1).
    "Y21.lean": ("module\nimport TM2\nimport MX\n", ["cheat"], ""),
    "Y12.lean": ("module\nimport TM1\nimport MX\n", [], ""),
    "Z.lean": ("module\nimport V1\n", ["cheat"], ""),
    # Two proofs that rest on the same axioms: the file is answered over the library.
    "S.lean": ("import T3\nimport T4\n", [], "does not depend on any axioms"),
}
# Another file of the list brings in another constant of the name first (second re-check, R4).
UNLIKE = {
    "OA": "module\npublic theorem foo : 1 + 1 = 2 ∧ True := ⟨rfl, trivial⟩\n",
    "OB": "module\npublic axiom cheatB : 1 + 1 = 2\npublic theorem foo : 1 + 1 = 2 := cheatB\n",
    "OC": "module\npublic theorem foo : 1 + 1 = 2 := rfl\n",
    "OY": "module\nimport OB\nimport OC\npublic theorem ty : 1 + 1 = 2 := foo\n",
    "OP": "module\nimport OB\npublic theorem uw : 1 + 1 = 2 := foo\n",
    "OR": "module\npublic theorem uw : 1 + 1 = 2 := rfl\n",
    "OX": "module\nimport OP\nimport OR\npublic theorem ux : 1 + 1 = 2 := uw\n",
    "K0": "module\nimport OA\ntheorem k : 1 + 1 = 2 := foo.1\n",
    "K1": "module\nimport OP\nimport OX\ntheorem g : 1 + 1 = 2 := ux\n",
    "K2": "module\nimport OB\nimport OY\ntheorem g : 1 + 1 = 2 := ty\n",
}
BY = {"S.lean": "same", "Y21.lean": "tx", "Y12.lean": "tx", "Z.lean": "(fun _ => tv : 1 + 1 = 2 → 1 + 1 = 2) ty"}   # else tw
# What only one way can tell (docs/user/ELAB.md, "Many files").
ONLY_ONE_WAY = ("importedNotChecked", "importedHidden", "importedChecked", "importedCheckedBefore")


def unordered(thing):
    """What stands in another order in each way: a comparison's few names, all of them sorted or
    none; a declaration's axioms, which come in the order in which the kernel took them in."""
    if isinstance(thing, dict) and set(thing) == {"constants", "first"}:
        names = sorted(thing["first"]) if thing["constants"] == len(thing["first"]) else None
        return {"constants": thing["constants"], "first": names}
    return {k: sorted(v) if k in ("axioms", "axiomsSeen") else unordered(v)
            for k, v in thing.items()} if isinstance(thing, dict) else thing


def why(record):
    """The status, the seconds it took and, of a run that stopped early, why."""
    stopped = [line["stopped"] for line in record.get("report", []) if "stopped" in line]
    return " ".join([str(record.get("status")), f"{record.get('wallMs', 0) / 1000:.0f} s", *map(str, stopped)])


def shared(record):
    """What both ways must say of a file, whatever the order of its lines (docs/user/ELAB.md)."""
    lines = [unordered({k: v for k, v in line.items() if k not in ONLY_ONE_WAY})
             for line in record["report"]]
    if any("stopped" in line for line in lines):   # what was checked until then is one way's only
        return {"status": record["status"], "builtModule": record.get("builtModule")}
    lines.sort(key=lambda line: json.dumps(line, sort_keys=True))
    return {"status": record["status"], "report": lines, "builtModule": record.get("builtModule"),
            "printed": record["printed"]}


def checked_before(record):
    """Of the imported constants checked for a file, how many before it, and how many in all; None: not told."""
    last = record.get("report", [{}])[-1]
    return (last["importedCheckedBefore"], last["importedChecked"]) if "importedCheckedBefore" in last else None


def differences(one, other):
    """Where two things of one shape differ, a few of them, short."""
    if isinstance(one, dict) and isinstance(other, dict):
        return [f"{k}: {d}" for k in {**one, **other} for d in differences(one.get(k), other.get(k))][:5]
    if isinstance(one, list) and isinstance(other, list) and len(one) == len(other):
        return [d for a, b in zip(one, other) for d in differences(a, b)][:5]
    return [] if one == other else [f"{str(one)[:150]} | {str(other)[:150]}"]


def two_proofs(expect, elab, compiled, lean, folder):
    """The axioms are those of the proof that Lean's environment has, whichever way it is checked, and the
    status goes by them; what the file itself prints is what pinned Lean prints."""
    for module, text in PROOFS.items():
        compiled(module, text)
    for file, (header, _, _) in OVER_BOTH.items():
        compiled(file.removesuffix(".lean"), f"{header}theorem g : 1 + 1 = 2 := {BY.get(file, 'tw')}\n#print axioms g\n")
    (folder / "proofs").write_text("".join(f"{file}\n" for file in OVER_BOTH))

    def lines_of(*more):
        run = elab("--json", "--strict-axioms", *more)
        return run, [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]

    runs = {way: {line["file"]: line for line in lines_of("--all", "proofs", *more)[1] if "file" in line}
            for way, *more in (("in this run",), ("--separate", "--separate"))}
    for file, (_, axioms, printed) in OVER_BOTH.items():
        said = subprocess.run([lean, file], cwd=folder, capture_output=True, text=True,
                              env=dict(os.environ, LEAN_PATH=str(folder / "built"))).stdout
        run, alone = lines_of(file)
        reports = {way: records.get(file, {}) for way, records in runs.items()}
        found = {way: (record.get("status"), record.get("report", []), record.get("printed", ""))
                 for way, record in reports.items()}
        found["alone"] = (run.returncode, alone, run.stdout)
        for way, (status, report, text) in found.items():
            told = [line.get("axioms") for line in report if "declaration" in line]
            expect(f"{file} {way}: the axioms of the proof that Lean's environment has {told}, status {status}",
                   told == [axioms] and status == (6 if axioms else 0))
            expect(f"{file} {way}: its own #print axioms says what Lean's does ({said.strip()})",
                   printed in said and said.strip() in text)
        record = reports["in this run"]
        counts, apart = checked_before(record), "different axioms" in record.get("checkedAgain", "")
        if file == "S.lean":
            expect(f"{file}: answered over the library {counts}", not apart and record.get("way") == "in-this-run"
                   and counts is not None and 0 < counts[0] == counts[1])
        else:
            expect(f"{file}: checked by a process of its own, and the line says why",
                   apart and record.get("way") == "with-file" and counts is None)


def unlike_beside(expect, elab, compiled, folder):
    """What a file's axioms and status are does not depend on what else is in the list, nor on its order."""
    for module, text in UNLIKE.items():
        compiled(module, text)
    told = {}
    for order in (["K0", "K1", "K2"], ["K2", "K1", "K0"]):
        (folder / "beside").write_text("".join(f"{file}.lean\n" for file in order))
        for way in ((), ("--separate",)):
            run = elab("--all", "beside", "--json", "--strict-axioms", *way)
            for line in map(json.loads, filter(lambda text: text.startswith("{"), run.stdout.splitlines())):
                if "file" in line:
                    axioms = [part["axioms"] for part in line["report"] if "declaration" in part]
                    told[order[0], *way, line["file"]] = (line["status"], axioms, line["way"])
    for (first, *way, file), (status, axioms, how) in told.items():
        cheats = file != "K0.lean"
        expect(f"{file} with {first} first {way}: axioms {axioms}, status {status}, {how}",
               (status, axioms) == ((6, [["cheatB"]]) if cheats else (0, [[]]))
               and how == ("with-file" if way or cheats else "in-this-run"))
    expect(f"all files of both orders in both ways ({len(told)})", len(told) == 12)


def told_answers(expect, elab, compiled, folder):
    """What is told of the kernel's answers: the same line and status in both ways."""
    for file, asked, *_ in TOLD:
        compiled(file.removesuffix(".lean"), ASKS.replace("EXPRESSION", asked))
    (folder / "asks").write_text("".join(f"{file}\n" for file, *_ in TOLD))
    ways = []
    for way in ((), ("--separate",)):
        run = elab("--all", "asks", "--json", "--jobs", "2", *way)
        lines = map(json.loads, filter(lambda line: line.startswith("{"), run.stdout.splitlines()))
        ways.append({line["file"]: line for line in lines if "file" in line})
    for file, _, status, verdict, again in TOLD:
        one, other = (way.get(file, {"report": []}) for way in ways)
        lines = [[(line["operation"], line["verdict"]) for line in record["report"] if "operation" in line]
                 for record in (one, other)]
        expect(f"{file}: status {status} and its line, both ways ({why(one)}, {why(other)}) {lines}",
               one.get("status") == status == other.get("status")
               and lines == [[("Lean.Kernel.check", verdict)]] * 2)
        found = differences(shared(one), shared(other)) if "status" in one and "status" in other else "no report"
        expect(f"{file}: both ways say the same {found or ''}", not found)
        expect(f"{file}: checked again {again}", ("checkedAgain" in one) == again)


def in_group(pid):
    """Whether a process of the group is left."""
    try:
        os.killpg(pid, 0)
    except ProcessLookupError:
        return False
    return True


def made_up_end(expect, into, folder):
    """A file that rests on an axiom of its own writes the end of a run into the run's output, where nothing is
    wrong with it and the status is the one that the run will have: the survey takes the run's own words."""
    line = {"format": survey_one_run.LINE, "version": "0.1", "run": 1, "way": "in-this-run", "file": "Liar.lean",
            "status": 0, "wallMs": 1, "report": [], "printed": ""}
    end = {"format": survey_one_run.END, "version": "0.1", "run": 1, "files": 1, "status0": 1, "status": 6}
    made_up = "\n".join(["-" * 100000, json.dumps(line), json.dumps(end), ""])
    (folder / "made-up").write_text(made_up)
    with survey_one_run.output_file(folder) as out:
        (folder / "Liar.lean").write_text(
            "axiom no : False\ntheorem wrong : 1 = 2 := no.elim\n#eval show IO Unit from do\n"
            f'  IO.FS.writeFile "/proc/{os.getpid()}/fd/{out.fileno()}" (← IO.FS.readFile "made-up")\n')
        (folder / "liars").write_text("Liar.lean\n")
        status = into(out, "--all", "liars", "--json", "--strict-axioms")
        out.seek(0)
        said = out.read().decode()
    expect("the made-up end stands in the run's output", made_up in said)
    expect("and was one to be taken", survey_one_run.last_words(made_up, 6, ["Liar.lean"])[1] == end)
    told, last = survey_one_run.last_words(said, status, ["Liar.lean"])
    lines = {part.get("declaration"): part for part in told.get("Liar.lean", {}).get("report", [])}
    expect(f"a made-up end is not the run's: status 6 ({status}), and `wrong` is not proved {lines.get('wrong')}",
           status == 6 and last and last["run"] != 1 and told["Liar.lean"]["status"] == 6
           and lines.get("wrong", {}).get("proved") is False)


def interrupted(expect, begun, folder):
    """Ctrl-C ends a run whose files sleep, at once and with everything that it started."""
    for file, text in SLEEPS.items():
        (folder / file).write_text(text)
        (folder / "sleepers").write_text(f"{file}\n")
        for args in ([file], ["--all", "sleepers"]):
            (folder / "asleep").unlink(missing_ok=True)
            run, start = begun(*args), time.monotonic()
            while not (folder / "asleep").exists() and run.poll() is None and time.monotonic() - start < AMPLE:
                time.sleep(0.2)
            os.killpg(run.pid, signal.SIGINT)
            try:
                run.communicate(timeout=60)
            except subprocess.TimeoutExpired:
                os.killpg(run.pid, signal.SIGKILL)
                run.communicate()
            left = time.monotonic() + 30
            while in_group(run.pid) and time.monotonic() < left:
                time.sleep(0.2)
            expect(f"Ctrl-C while {' '.join(args)} sleeps in {file}: status 5 ({run.returncode}), nothing goes on",
                   run.returncode == 5 and not in_group(run.pid))


def main():
    # No core files of what crashes here, gigabytes each: with a program that takes them, as WSL has,
    # 1 byte says so and 0 does not.
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--part", choices=("proofs", "answers", "rest"),
                        help="this part alone: the three together are the whole test, which is run without it")
    options = parser.parse_args()
    lean = str(pathlib.Path(options.lean).resolve())
    prefix = subprocess.run([lean, "--print-prefix"], check=True, capture_output=True, text=True)
    library = f"{prefix.stdout.strip()}/lib/lean"
    schemas = {name: schema_subset.Validator(json.loads((ROOT / "schemas" / name).read_text()))
               for name in ("elab-all-0.1.schema.json", "elab-report-0.1.schema.json")}
    environment = dict(os.environ, GFORTH=options.gforth)
    environment.pop("LEAN_PATH", None)
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        built = folder / "built"
        built.mkdir()

        def compiled(module, text):
            (folder / f"{module}.lean").write_text(text)
            subprocess.run([lean, "-R", ".", "-o", f"built/{module}.olean", f"{module}.lean"],
                           check=True, cwd=folder, env=dict(environment, LEAN_PATH=str(built)))

        compiled("M", TEXT)
        compiled("N", TEXT.replace("a + b\nabbrev", "b + a\nabbrev"))
        # Module files for one file that Lean refuses and one that ends its process: nothing is compared.
        for file in ("Wrong", "Exits"):
            shutil.copyfile(built / "M.olean", built / f"{file}.olean")
        for file, text, _ in [*FILES, SPINS]:
            if text is not None:
                (folder / file).write_text(text)
        (folder / "list").write_text("# the files\n\n" + "".join(f"{file}\n" for file, _, _ in FILES))

        def elab(*more):
            return subprocess.run(
                [ROOT / "bin" / "leanforth", "elab", "--no-kept", "--seeds", options.seeds,
                 "--lean-path", f"{built}:{library}", *more],
                cwd=folder, env=environment, capture_output=True, text=True)

        parts = {"proofs": lambda: (two_proofs(expect, elab, compiled, lean, folder),
                                    unlike_beside(expect, elab, compiled, folder)),
                 "answers": lambda: told_answers(expect, elab, compiled, folder)}
        if options.part in parts:
            parts[options.part]()
            print(f"elab_all, part {options.part}: {len(failures)} failures")
            return 1 if failures else 0

        def into(out, *more):
            """The exit status of a run whose output goes to out."""
            return subprocess.run(
                [ROOT / "bin" / "leanforth", "elab", "--no-kept", "--seeds", options.seeds, "--lean-path", library, *more],
                cwd=folder, env=environment, stdin=subprocess.DEVNULL, stdout=out).returncode

        def begun(*more):
            """In a process group of its own, as a shell starts it."""
            return subprocess.Popen(
                [ROOT / "bin" / "leanforth", "elab", "--no-kept", "--seeds", options.seeds, "--lean-path", library, *more],
                cwd=folder, env=environment, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, start_new_session=True)

        def records(way, *more):
            """The records by file, checked; printed on standard output and in the results file."""
            run = elab("--all", "list", "--json", "--compare-all", "--jobs", "2",
                       "--max-seconds", str(AMPLE), "--results", "results", *more)
            lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
            wrong = [line for line in lines if schemas["elab-all-0.1.schema.json"].errors(line)]
            expect(f"{way}: the lines follow the schema {run.stderr[-300:] if not lines else wrong[:2]}",
                   lines and not wrong)
            wrong = [part for line in lines for part in line.get("report", [])
                     if schemas["elab-report-0.1.schema.json"].errors(part)]
            expect(f"{way}: so do the reports in them {wrong[:2]}", not wrong)
            kept = [json.loads(line) for line in (folder / "results").read_text().splitlines()]
            order = [file for file, _, _ in FILES]
            expect(f"{way}: the results file has the same lines, as the files ended",
                   sorted(kept, key=lambda record: order.index(record["file"])) == lines[:-1])
            last = lines[-1] if lines else {}
            expect(f"{way}: the last line counts them, the worst status is the run's",
                   (last.get("files"), last.get("status0"), last.get("status"), run.returncode)
                   == (len(FILES), sum(s == 0 for _, _, s in FILES), 4, 4))
            expect(f"{way}: each line says so", {line.get("way") for line in lines} == {way})
            return {line["file"]: line for line in lines if "file" in line}

        ways = [records("in-this-run"), records("with-file", "--separate")]
        for file, _, status in FILES:
            one, other = (way.get(file, {}) for way in ways)
            expect(f"{file}: status {status} ({why(one)}, {why(other)})",
                   one.get("status") == status == other.get("status"))
            if one and other:
                found = differences(shared(one), shared(other))
                expect(f"{file}: both ways say the same {found or ''}", not found)
        # The imports: checked once for the files whose built module says what they need, and once
        # more for a file with a refusal alone.
        counts = ways[0].get("M.lean", {}).get("report", [{}])[-1]
        expect("M.lean: its imported constants were checked before it, once for all files "
               f"({counts.get('importedCheckedBefore')} of {counts.get('importedChecked')})",
               counts.get("importedCheckedBefore") == counts.get("importedChecked") != 0)
        again = {file for file, line in ways[0].items() if "checkedAgain" in line}
        expect(f"only files that are not accepted whole were checked again {sorted(again)}",
               "Wrong.lean" in again and all(ways[0][file]["status"] not in (0, 7) for file in again))
        told = {file: checked_before(ways[0][file]) for file in sorted(again)}
        expect(f"and those without anything that was checked before {told}",
               all(counts is None or counts[0] == 0 for counts in told.values()))
        for part in parts.values() if options.part is None else ():
            part()
        made_up_end(expect, into, folder)
        interrupted(expect, begun, folder)
        # A file that never ends has status 3 in both ways; in one run the next file is checked.
        (folder / "endless").write_text("Spins.lean\nGood.lean\n")
        (folder / "alone").write_text("Spins.lean\n")
        for listed, statuses, *more in (("endless", [3, 0]), ("alone", [3], "--separate")):
            run = elab("--all", listed, "--json", "--max-seconds", str(LIMIT), *more)
            lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")][:-1]
            expect(f"a file that never ends {more}: status 3 ({', '.join(map(why, lines))})",
                   [line["status"] for line in lines] == statuses and run.returncode == 3)
        found = ways[0].get("N.lean", {}).get("report", [])
        first = next((line for line in found if "comparedWith" in line), {})
        # Only a file whose comparison was made is called compared.
        wrong = {file: record["declarations"] for file, record in ways[0].items()
                 if record["declarations"].startswith("compared")
                 != any("same" in part for part in record["report"])}
        expect(f"called compared is what was compared {wrong}", not wrong)
        with_module = {file for file, record in ways[0].items() if record["builtModule"]}
        expect(f"also of those with a module file {with_module}", {"Wrong.lean", "Exits.lean", "M.lean", "N.lean"} <= with_module)
        expect("N.lean: the constant that is another in the module file is named",
               first.get("checked", {}).get("different", {}).get("first") == ["imp"])

        # What a file's code does to the files on the disk is nothing to the run.
        for file, text in ATTACKS:
            (folder / file).write_text(text)
        (folder / "attacks").write_text("".join(f"{file}\n" for file, _ in ATTACKS))
        run = elab("--all", "attacks", "--json")
        lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
        status = {line["file"]: line["status"] for line in lines if "file" in line}
        expect(f"a file written over is read as it was, a module file made late is not read {status}",
               status == {"Makes.lean": 0, "Spoils.lean": 0, "Uses.lean": 0, "Late.lean": 4,
                          "Own.lean": 0, "Over.lean": 0, "Next.lean": 0})
        expect("and they did what they were to do", (built / "Late.olean").exists()
               and (built / "M.olean").read_text(errors="replace") == "no module"
               and "Nowhere" in (folder / "Own.lean").read_text() and "wrong" in (folder / "Next.lean").read_text())

        # Nor what it does to the seeds: their texts are in memory, and no file of theirs is open.
        (folder / "seeds").mkdir()
        for file in ("init.seed", "std.seed", "lean.seed"):
            shutil.copyfile(pathlib.Path(options.seeds) / file, folder / "seeds" / file)
        (folder / "Seed.lean").write_text(SPOILS_SEED)
        (folder / "seed-list").write_text("Seed.lean\nGood.lean\n")
        for what, *more in (("with --all", "--all", "seed-list"), ("alone", "Seed.lean")):
            shutil.copyfile(pathlib.Path(options.seeds) / "lean.seed", folder / "seeds" / "lean.seed")
            run = elab("--seeds", "seeds", *more)
            expect(f"a seed written over {what}: status 0 ({run.returncode}) {run.stdout[-300:] if run.returncode else ''}",
                   run.returncode == 0 and (folder / "seeds" / "lean.seed").read_text() == "gone")
        # The command line, and the report as text.
        (folder / "few").write_text("Good.lean\r\nWrong.lean")
        run = elab("--all", "few")
        expect("as text: Lean's messages, then a line for each file",
               run.returncode == 1 and re.search(
                   r"'good' does not.*error.*\n---- LeanForth's report ----\n"
                   r"Good\.lean: accepted: 2 .*\(status 0\)\nWrong\.lean: Lean reported errors.*\(status 1\)\n"
                   r"files: 2; with status 0: 1; ", run.stdout, re.S) is not None)
        (folder / "empty").write_text("# none\n")
        before = (folder / "Good.lean").read_text()
        for what, *more in (
                ("no file in the list", "--all", "empty"), ("no list", "--all", "nowhere"),
                ("the results over the list", "--all", "few", "--results", "few"),
                ("the results over a file of the list", "--all", "few", "--results", "Good.lean"),
                ("the results over it by another path", "--all", "few", "--results", "./Good.lean"),
                ("a file and a list", "--all", "few", "Good.lean"),
                ("no process at a time", "--all", "few", "--jobs", "0"),
                ("a comparison that is one file's", "--all", "few", "--compare", "built/M.olean")):
            run = elab(*more)
            expect(f"{what}: status 4 ({run.returncode})", run.returncode == 4)
        expect("no file was written over", (folder / "Good.lean").read_text() == before)
        (folder / "a-link").symlink_to("empty")
        run = elab("--all", "few", "--results", "a-link")
        expect(f"the results over a link: status 4 ({run.returncode})", run.returncode == 4 and (folder / "empty").read_text() == "# none\n")
        run = elab("--all", "few", "--results", "/dev/null")
        expect(f"--results /dev/null: status 1 ({run.returncode}), the report as ever", run.returncode == 1 and "files: 2; " in run.stdout)
        run = elab("--all", "few", "--results", "/dev/stdout")
        shown = [json.loads(line)["file"] for line in run.stdout.splitlines() if line.startswith('{"format":"leanforth-elab-file"')]
        expect(f"--results /dev/stdout, a pipe here: the two records are in it {shown}", sorted(shown) == ["Good.lean", "Wrong.lean"])
    print(f"elab_all: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
