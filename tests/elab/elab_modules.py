#!/usr/bin/env python3
"""Files with a `module` header: bin/leanforth elab against pinned Lean (make test-elab-modules).

  python3 tests/elab/elab_modules.py --seeds DIR --lean LEAN --gforth GFORTH [--only CASE]... [--all] [--part I/N]

modules.txt's modules are compiled by pinned Lean, its cases run by `lean` and by LeanForth in the
modules' folder, module A as AlteredParts.lean changed it when the case asks. A failure is any of:
pinned Lean's status or LeanForth's is not the case's; no line of the report starts as a "says" line
asks; the report has a "never" text; the output has none of a "prints" text; an accepted declaration's axioms are not those of Lean's
`#print axioms` (not asked of an altered module: Lean reads the axioms its parts store). A case with a
"command" line runs bin/leanforth itself, with that line's options: `text` for none, or `--json`.


Each case with a `module` header is then run with --trust-imports too, but not with --all (ADR 0026): status 6 for 0, else
the same one, but where a "trusted" line gives another; "trusted-says" and "trusted-never" are as "says"
and "never". Of every such report: its first line says that it is no full check, it has no "accepted" that is not
"accepted on trust", and its status is not 0.

--all runs the cases as lists of elab --all, in one run and with --separate; each has its own module there, so that the
checks go on over the library's constants, and a run (or part) where none does fails. --part I/N takes every N-th case from the I-th on, for runs side by side.
"""
import argparse, json, os, pathlib, re, shutil, subprocess, sys, tempfile, time

from elab_all import differences, shared
from elab_corpus import BEGIN, HERE, ROOT, Server, axiom_failures, known, lean_run, part, toolchain

FIELDS = ("lean", "status", "says", "never", "prints", "variant", "command", "listed-status", "listed-says",
          "listed-uses", "trusted", "trusted-says", "trusted-never")
FIRST = "TRUSTED IMPORTS (--trust-imports): what the imports hide was not checked; this is not a full check"


def sections(path):
    """[(kind, name, {field: [values]}, text)] of modules.txt."""
    found = []
    for part in re.split(r"(?m)^=== ", path.read_text())[1:]:
        title, body = part.split("\n", 1)
        kind, name = title.split()
        fields, lines = {field: [] for field in FIELDS}, body.splitlines()
        while kind == "case" and lines[0].split(" ")[0] in FIELDS:
            field, value = lines.pop(0).split(" ", 1)
            fields[field].append(value)
        if any(other[:2] == (kind, name) for other in found):
            sys.exit(f"{path.name}: two of the name: {kind} {name}")   # the second would replace the first's file
        found.append((kind, name, fields, "\n".join(lines) + "\n"))
    return found


def compiled(lean, folder, parts):
    """The modules' files, and the folders of A's variants."""
    for kind, name, _, text in parts:
        if kind == "module":
            (folder / f"{name}.lean").write_text(text)
            subprocess.run([lean, "-R", ".", "-o", f"{name}.olean", f"{name}.lean"], check=True,
                           cwd=folder)
    subprocess.run([lean, "-DwarningAsError=true", "--run", HERE / "AlteredParts.lean", folder], check=True)
    parts_of = {"no-private-part": ("olean", "olean.server"), "other-build": ("olean", "olean.server")}
    for variant, endings in parts_of.items():
        (folder / variant).mkdir()
        for ending in endings:
            shutil.copy(folder / f"A.{ending}", folder / variant)
    shutil.copy(folder / "B.olean.private", folder / "other-build" / "A.olean.private")
    for variant in folder.iterdir():
        if variant.is_dir():
            for ending in ("ir", "ir.sig"):
                shutil.copy(folder / f"A.{ending}", variant)


def engine_itself(gforth):
    """The Gforth that scripts/gforth-strict.sh runs, else GFORTH. The wrapper writes standard error after the run has
    ended, so what Lean's code wrote there (a PANIC) came after the last line of a file's own process, which --separate
    reads. What the wrapper is for bin/leanforth does itself: a run that ended otherwise than by a verdict is status 5."""
    return os.environ.get("LEANFORTH_GFORTH") or gforth if pathlib.Path(gforth).name == "gforth-strict.sh" else gforth


def command_run(gforth, path, options):
    """(status, all that is printed) of the command itself."""
    run = subprocess.run([ROOT / "bin" / "leanforth", "elab", "--no-kept", *options, path.name], text=True, timeout=600,
                         env=dict(os.environ, GFORTH=gforth), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return run.returncode, run.stdout


def report_lines(output, command):
    """What a reader takes for the report: after the last first line or, of JSON, after the last empty one."""
    # Which way the checker ran is not asked here: the cases run both ways.
    # On machine code the line has four fields more; a word that got none, or no room for it, still shows.
    output = re.sub(r'"machineCode":(true|false),("checkerMachineCode":(true|false),"machineCodeRefused":0,'
                    r'"machineCodeWords":\d+,"machineCodeWordsNoRoom":0,)?', "", output)
    return output.split("\n\n" if "--json" in command else BEGIN)[-1].splitlines()


def trusted_failures(server, gforth, path, fields):
    """(LeanForth's status, its report, what is wrong) of the case with --trust-imports."""
    command = [] if fields["command"] == ["text"] else fields["command"]
    got, report = command_run(gforth, path, [*command, "--trust-imports"]) if fields["command"] \
        else server.run(f"trust {path.name}")
    plain = int((fields["status"] or ["0"])[0])
    wanted = int((fields["trusted"] or [plain or 6])[0])
    lines = report_lines(report, command)
    text = "\n".join(lines)
    bad = [] if got == wanted and got != 0 else [f"with --trust-imports the status is {got}, not {wanted}"]
    if "--json" in command:
        bad += [] if '"importsTrusted":true' in text and '"accepted":0,' in text else ["not said to be on trust"]
    elif lines[:1] != [FIRST]:
        bad.append("the report does not begin with the line of --trust-imports")
    bare = [line for line in lines if re.search(r"\baccepted\b(?! on trust)", line)
            and '"accepted":0' not in line and not line.startswith("error: ")]
    bad += [f"accepted without `on trust`: {line}" for line in bare]
    bad += [f"no line of the report starts with: {start}" for start in fields["trusted-says"]
            if not any(line.startswith(start) for line in lines)]
    bad += [f"the report has: {held}" for held in fields["trusted-never"] if held in text]
    return got, report, bad


def case_failures(server, gforth, lean, folder, path, fields):
    """(LeanForth's status, its report, what is wrong) of one case written to path."""
    lean_status, lean_text = lean_run(lean, path)
    command = [] if fields["command"] == ["text"] else fields["command"]
    got, report = command_run(gforth, path, command) if fields["command"] else server.run(path.name)
    wanted_lean, wanted = (int((fields[f] or ["0"])[0]) for f in ("lean", "status"))
    lines = report_lines(report, command)
    bad = [] if lean_status == wanted_lean else [f"pinned Lean's status is {lean_status}: {lean_text}"]
    bad += [] if got == wanted else [f"LeanForth's status is {got}, not {wanted}"]
    bad += [f"no line of the report starts with: {start}" for start in fields["says"]
            if not any(line.startswith(start) for line in lines)]
    bad += [f"the report has: {text}" for text in fields["never"] if text in "\n".join(lines)]
    bad += [f"the output has no: {text}" for text in fields["prints"] if text not in report]
    if got == 0 and lean_status == 0 and not fields["variant"]:   # Lean has no axioms of a declaration that it refused
        bad += axiom_failures(lean, path, path.read_text(), "\n".join(lines))   # not of a line that the file's code wrote
    return got, report, bad


REASONED = re.compile(r": (rejected|not checked|not proved|not supported yet by LeanForth): ")


def without_user(line):
    """A reason without which import the name was met in: only the check of units handed over always says it."""
    return re.sub(r"it uses the imported '[^']*': ", "", line)


def without_users(report):
    for line in report.get("report", []):
        if "reason" in line:
            line["reason"] = without_user(line["reason"])
    return report


def uses_failures(counts, ways):
    """What is wrong with the imported constants that a "listed-uses" case names for each way; they are
    then taken out of the reports, as all else must be equal."""
    bad = []
    for wanted, (way, record) in zip(counts.split(), ways.items(), strict=True):
        found = [line.pop("importedConstants") for line in record.get("report", []) if "importedConstants" in line]
        bad += [] if found == [int(wanted)] else [f"{way}: uses {found}, not {wanted}"]
    return bad


def refusals(record):
    """The lines that `elab` prints as text for the refusals and the stop of a file's record."""
    lines = record.get("report", [])
    return ([f"{line.get('declaration') or line['operation']}: {line['verdict']}: {without_user(line['reason'])}"
             for line in lines if "reason" in line] + [f"error: {line['stopped']}" for line in lines if "stopped" in line])


def built(lean, folder, file):
    """The module of a case, over the modules that nobody altered; none when Lean refuses the file."""
    subprocess.run(["bash", "-c", 'ulimit -v 16000000; exec "$@"', "lean", lean, "-j", "2", "-R", ".", "-o",
                    pathlib.Path(file).with_suffix(".olean"), file], cwd=folder, stdin=subprocess.DEVNULL,
                   capture_output=True, timeout=300)


def listed_runs(gforth, lean, folder, cases):
    """(file, name, fields, {way: record}) of each case, a list for each variant, each list run in both ways.

    Each case has its own module there, from which the library's process plans what the check needs of its imports."""
    altered = folder / "altered"
    for variant in sorted({v for _, fields, _ in cases for v in fields["variant"] or [""]}):
        altered.unlink(missing_ok=True)
        files = {}
        for name, fields, text in cases:
            if (fields["variant"] or [""]) == [variant]:
                file = "".join(word.capitalize() for word in name.split("-")) + ".lean"
                (folder / file).write_text(text)
                files[file] = (name, fields)
                built(lean, folder, file)
        if variant:
            altered.symlink_to(folder / variant)
        (folder / "list").write_text("".join(f"{file}\n" for file in files))
        ways = {}
        for way, *more in (("in-this-run",), ("with-file", "--separate")):
            run = subprocess.run([ROOT / "bin" / "leanforth", "elab", "--no-kept", "--all", "list", "--json", "--jobs", "2", *more],
                                 text=True, env=dict(os.environ, GFORTH=engine_itself(gforth)), capture_output=True)
            records = [json.loads(line) for line in run.stdout.splitlines() if line.startswith('{"format"')]
            ways[way] = {record["file"]: record for record in records if "file" in record}
        yield from ((file, *files[file], {way: ways[way].get(file, {}) for way in ways}) for file in files)
    altered.unlink(missing_ok=True)


def listed_failures(file, fields, ways):
    """What is wrong with the two reports of one file."""
    module, bad = file.removesuffix(".lean"), []
    apart = fields["listed-status"] + fields["listed-says"]
    for way, record in ways.items():
        listed = way == "in-this-run"
        wanted = int(((listed and fields["listed-status"]) or fields["status"] or ["0"])[0])
        bad += [] if record.get("status") == wanted else [f"{way}: status {record.get('status')}, not {wanted}"]
        lines = refusals(record)
        said = fields["listed-says"] if listed and apart else fields["says"]
        bad += [f"{way}: no refusal starts with: {start}" for start in said
                if (REASONED.search(start) or start.startswith("error: "))
                and not any(line.startswith(without_user(start.replace("_private.Test.", f"_private.{module}.")))
                            for line in lines)]
    for counts in fields["listed-uses"]:
        bad += uses_failures(counts, ways)
    if all(ways.values()) and not apart:
        bad += [f"the ways differ: {d}" for d in differences(*(without_users(shared(r)) for r in ways.values()))]
    return bad


def main_listed(gforth, lean, folder, parts, only, taken_part):
    cases = [(name, fields, text) for kind, name, fields, text in parts
             if kind == "case" and (not only or name in only)][taken_part]
    failures, taken = [], 0
    for file, name, fields, ways in listed_runs(gforth, lean, folder, cases):
        taken += ways["in-this-run"].get("report", [{}])[-1].get("importedCheckedBefore", 0)
        bad = listed_failures(file, fields, ways)
        print(f"{name}: status {', '.join(str(record.get('status')) for record in ways.values())}"
              + (": FAILED" if bad else ""), flush=True)
        if bad:
            failures.append(name)
            print("\n".join([*bad, *(f"{way}: {line}" for way in ways for line in refusals(ways[way]))]))
    if not taken and not only:
        failures.append("(no check went over a constant of the library)")
    print(f"elab modules, listed: {len(cases)} cases, {taken} imported constants checked before, "
          f"{len(failures)} failures {' '.join(failures)}")
    return 1 if failures or not cases else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--only", action="append")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--part", type=part, default=slice(None), metavar="I/N",
                        help="every N-th case from the I-th on")
    options = parser.parse_args()
    failures, runs, parts = [], 0, sections(HERE / "modules.txt")
    known(options.only, [case[1] for case in parts if case[0] == "case"])
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        library = toolchain(options.lean) / "lib" / "lean"
        os.environ.update(LEANFORTH_SEEDS=options.seeds, LEAN_PATH=f"altered:{folder}:{library}")
        os.chdir(folder)
        compiled(options.lean, folder, parts)
        if options.all:
            return main_listed(options.gforth, options.lean, folder, parts, options.only, options.part)
        server = Server(options.gforth, folder, folder)
        cases = [case[1:] for case in parts if case[0] == "case" and (not options.only or case[1] in options.only)]
        for name, fields, text in cases[options.part]:
            path, altered = folder / "Test.lean", folder / "altered"
            path.write_text(text)
            altered.unlink(missing_ok=True)
            if fields["variant"]:
                altered.symlink_to(folder / fields["variant"][0])
            tried = [(name, lambda: case_failures(server, options.gforth, options.lean, folder, path, fields)),
                     (f"{name} --trust-imports", lambda: trusted_failures(server, options.gforth, path, fields))]
            for what, failures_of in tried if text.startswith("module\n") else tried[:1]:
                path.write_text(text)       # axiom_failures adds lines of its own to the file
                started, runs = time.time(), runs + 1
                got, report, bad = failures_of()
                print(f"{what}: status {got}, {time.time() - started:.1f} s" + (": FAILED" if bad else ""),
                      flush=True)
                if bad:
                    failures.append(what)
                    print("\n".join(bad) + "\n" + report)
        server.close()
    print(f"elab modules: {runs} cases, {len(failures)} failures {' '.join(failures)}")
    return 1 if failures or not runs else 0


if __name__ == "__main__":
    sys.exit(main())
