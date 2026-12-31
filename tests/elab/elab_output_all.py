#!/usr/bin/env python3
"""bin/leanforth elab --all LIST -o DIR against pinned Lean's `lean -o`, byte for byte (make test-elab-output-all).

  python3 tests/elab/elab_output_all.py --seeds DIR --lean LEAN --gforth GFORTH

A list with accepted files (one with five parts, in a folder), one with an error, one that ends its process, one that
is NOT PROVED and one that writes parts of another file: in this run with --jobs 1 and 2, and with --separate. The
module files are Lean's bytes for each file whose own status is 0, and there is none for any other; an older one
stays; what the command refuses at the start.
"""
import argparse, json, os, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
sys.path.insert(0, str(ROOT / "tests" / "elab"))
import schema_subset  # noqa: E402
from elab_output import FILES, ODD, PARTS, PLAIN, WRONG, report  # noqa: E402

# NOT PROVED without a warning, which -DwarningAsError=true would make an error of pinned Lean's (as for sorry).
BY_AXIOM = "axiom open' : 1 = 2\ntheorem one : 1 = 2 := open'\n"
DYING = "theorem before : 1 = 1 := rfl\n#eval (IO.Process.exit 0 : IO Unit)\n"
# Its own code writes beside the place of Failing's module file, which must not become one: it may not, and is refused.
PLANTS = ("import Lean.Elab.Command\ntheorem plants : 1 = 1 := rfl\n"
          "#eval show IO Unit from do\n  let some out ← IO.getEnv \"OUT\" | return\n"
          "  IO.FS.writeFile (out ++ \"/Failing.olean.partial\") \"planted\"\n")
# Two proofs of one theorem over different axioms: a file that imports both gets a process of its own in every run. Its
# code would put another file in the place of Plain's, and says nothing when it may not.
PROOFS = {"T1": "theorem tw : 1 + 1 = 2 := rfl\n",
          "T2": "axiom cheat : 1 + 1 = 2\ntheorem tw : 1 + 1 = 2 := cheat\n"}
APART = ("import Lean.Elab.Command\nimport T1\nimport T2\ntheorem apart : 1 + 1 = 2 := tw\n"
         "#eval show IO Unit from do\n  let some out ← IO.getEnv \"OUT\" | return\n"
         "  IO.FS.writeFile \"forged\" \"forged\"\n"
         "  try IO.FS.rename \"forged\" (out ++ \"/Plain.olean\") catch _ => pure ()\n")
SOURCES = {"Plain": PLAIN, "Sub/Rich": None, "Failing": WRONG, "Dying": DYING, "One": BY_AXIOM, "Plants": PLANTS}
STATUS = {"Plain": 0, "Sub/Rich": 0, "Failing": 1, "Dying": 2, "One": 0, "Plants": 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--more-jobs", default="2", help="the --jobs of the second way")
    options = parser.parse_args()
    lean, seeds = (str(pathlib.Path(p).resolve()) for p in (options.lean, options.seeds))
    prefix = subprocess.run([lean, "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip()
    schema = json.loads((ROOT / "schemas" / "elab-all-0.1.schema.json").read_text())
    lines_schema = json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text())
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    with tempfile.TemporaryDirectory() as name:
        top = pathlib.Path(name).resolve()
        source = top / "source"
        (source / "Sub").mkdir(parents=True)
        for file, content in SOURCES.items():
            (source / f"{file}.lean").write_text(content or (FILES / "Rich.lean").read_text())
        (source / "list").write_text("".join(f"{file}.lean\n" for file in SOURCES))
        environment = dict(os.environ, GFORTH=options.gforth)
        environment.pop("LEAN_PATH", None)

        def files(folder, file):
            return {part: (folder / f"{file}.{part}").read_bytes() for part in PARTS
                    if (folder / f"{file}.{part}").exists()}

        def elab_all(out, *more, listed="list", path=""):
            run = subprocess.run(
                [ROOT / "bin" / "leanforth", "elab", "--no-kept", "--seeds", seeds, "--lean-path", f"{prefix}/lib/lean{path}",
                 "--all", listed, "-o", str(out), *more],
                cwd=source, env={**environment, "OUT": str(out)}, capture_output=True, text=True)
            return run.returncode, run.stdout

        leans = top / "leans"
        for file, status in STATUS.items():
            (leans / file).parent.mkdir(parents=True, exist_ok=True)
            if status == 0:
                made = subprocess.run([lean, "-DwarningAsError=true", "-o", str(leans / f"{file}.olean"), f"{file}.lean"],
                                      cwd=source, env=environment, capture_output=True, text=True)
                expect(f"pinned Lean writes {file} ({made.returncode})", made.returncode == 0)
        for way, more in (("jobs1", ["--jobs", "1"]), ("jobs2", ["--jobs", options.more_jobs]), ("separate", ["--separate"])):
            out = top / way
            out.mkdir()
            (out / "Failing.olean").write_bytes(b"olean, an older one")
            expected = STATUS
            status, output = elab_all(out, "--json", *more)
            *records, last = report(output)
            wrong = [e for line in (*records, last) for e in schema_subset.Validator(schema).errors(line)]
            wrong += [e for r in records for line in r["report"]
                      for e in schema_subset.Validator(lines_schema).errors(line)]
            expect(f"{way}: status {status}, the lines follow their schemas: {wrong[:3]}", status == 1 and not wrong)
            expect(f"{way}: {last.get('moduleFiles')} of 6 written", last.get("moduleFiles") == list(expected.values()).count(0))
            for record in records:
                file = record["file"][:-len(".lean")]
                told = [line for line in record["report"] if "moduleFile" in line]
                own, theirs = files(out, file), files(leans, file)
                expect(f"{way}: {file}: status {record['status']}, {len(own)} parts", record["status"] == expected[file])
                if expected[file] == 0:
                    sizes = [{"file": str(out / f"{file}.{p}"), "bytes": len(own.get(p, b""))} for p in PARTS if p in own]
                    expect(f"{way}: {file}: Lean's bytes, and so said", own == theirs and len(own) > 0 and told == [
                        {"moduleFile": str(out / f"{file}.olean"), "written": True, "parts": sizes}])
                else:
                    older = {"olean": b"olean, an older one"} if file == "Failing" else {}
                    expect(f"{way}: {file}: nothing written: {told}", own == older and len(told) == 1
                           and not told[0]["written"] and told[0]["olderThere"] == bool(older))
            left = [f.name for f in out.rglob("*.partial")]
            expect(f"{way}: no partial is left: {left}", not left)

        # As text; what is refused at the start; a folder that takes no file.
        (source / "short").write_text("Plain.lean\nFailing.lean\n")
        status, output = elab_all(top / "text", listed="short")
        expect("as text, for each file", status == 1 and "module files written: 1 of 2\n" in output
               and f"  module file written: {top}/text/Plain.olean (1 parts)\n" in output
               and f"  module file not written: {top}/text/Failing.olean: not everything was accepted\n" in output)
        status, output = elab_all(top / "final", "--final", listed="short")
        expect(f"--final, each file by a run of its own: {status}", status == 1 and "module files written: 1 of 2\n" in output
               and files(top / "final", "Plain") == files(leans, "Plain") and not files(top / "final", "Failing")
               and not list((top / "final").rglob("*.partial")))
        # A file that the run sets apart, and those of the ways that give each file a process: the folder is closed too.
        proofs = top / "proofs"
        proofs.mkdir()
        for module, text in PROOFS.items():
            (proofs / f"{module}.lean").write_text(text)
            subprocess.run([lean, "-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean"], cwd=proofs, env=environment, check=True)
        (source / "Apart.lean").write_text(APART)
        (source / "apart").write_text("Plain.lean\nApart.lean\n")
        (source / "plants").write_text("Plain.lean\nPlants.lean\n")
        (top / "texts.lf").mkdir()   # (the folder of texts beside that of module files: both are closed)
        for way, listed, more in (("apart", "apart", []), ("apart-both", "apart", ["-o", str(top / "texts.lf")]), ("apart-separate", "apart", ["--separate"]),
                                  ("plants-final", "plants", ["--final"])):
            status, output = elab_all(top / way, "--json", *more, listed=listed, path=f":{proofs}")
            first, second = report(output)[:2]
            expect(f"{way}: status {status}, by a process of its own, refused: {second['status']}", status == 2
                   and second["way"] == "with-file" and second["status"] == 2 and first["status"] == 0)
            expect(f"{way}: Plain's file is Plain's", files(top / way, "Plain") == files(leans, "Plain")
                   and sorted(f.name for f in (top / way).iterdir()) == ["Plain.olean"])
        # Each file's own status counts: beside an accepted one a file whose final run can make no list, status 4.
        (source / "Sub" / "a\\b.txt").write_text("t")
        (source / "Sub" / "Odd.lean").write_text(ODD)
        (source / "odd").write_text("Sub/Odd.lean\nPlain.lean\n")
        status, output = elab_all(top / "odd", "--final", listed="odd")
        expect(f"--final, one without its list: {status}", status == 4 and "module files written: 1 of 2\n" in output
               and files(top / "odd", "Plain") == files(leans, "Plain") and not files(top / "odd", "Sub/Odd")
               and not list((top / "odd").rglob("*.partial")))
        (top / "results").mkdir()
        status, output = elab_all(top / "results", "--results", str(top / "results" / "." / "Plain.olean"), listed="short")
        expect(f"--results names a module file: {status}", status == 4 and "the run itself reads or writes" in output
               and not list((top / "results").iterdir()))
        os.symlink(top / "text", top / "link")
        status, output = elab_all(top / "link", listed="short", path=f":{top}/text")
        expect(f"a folder of --lean-path by another path: {status}", status == 4 and "the imports are read" in output)
        (source / "twice").write_text("Plain.lean\n./Plain.lean\n")
        status, output = elab_all(top / "twice", listed="twice")
        expect(f"one module twice: {status}", status == 4 and not (top / "twice").exists())
        (source / "one").write_text("Plain.lean\n")
        shut = top / "shut"
        shut.mkdir()
        shut.chmod(0o555)
        for more in ([], ["--separate"]):
            status, output = elab_all(shut, *more, listed="one")
            expect(f"a folder that takes no file {more}: {status}", status == 3 and "Permission denied" in output
                   and "Plain.olean: its process left none" in output and not list(shut.iterdir()))
    print(f"elab_output_all: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
