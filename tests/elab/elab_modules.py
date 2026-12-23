#!/usr/bin/env python3
"""Files with a `module` header: bin/leanforth elab against pinned Lean (make test-elab-modules).

  python3 tests/elab/elab_modules.py --seeds DIR --lean LEAN --gforth GFORTH [--only CASE]...

modules.txt's modules are compiled by pinned Lean, its cases run by `lean` and by LeanForth in the
modules' folder, module A as AlteredParts.lean changed it when the case asks. A failure is any of:
pinned Lean's status or LeanForth's is not the case's; no line of the report starts as a "says" line
asks; the report has a "never" text; the output has none of a "prints" text; an accepted declaration's axioms are not those of Lean's
`#print axioms` (not asked of an altered module: Lean reads the axioms its parts store). A case with a
"command" line runs bin/leanforth itself, with that line's options: `text` for none, or `--json`.

Each case with a `module` header is then run with --trust-imports too (ADR 0026): status 6 for 0, else
the same one, but where a "trusted" line gives another; "trusted-says" and "trusted-never" are as "says"
and "never". Of every such report: its first line says that it is no full check, it has no "accepted" that is not
"accepted on trust", and its status is not 0.
"""
import argparse, os, pathlib, re, shutil, subprocess, sys, tempfile, time

from elab_corpus import BEGIN, HERE, ROOT, Server, axiom_failures, lean_run, toolchain

FIELDS = ("lean", "status", "says", "never", "prints", "variant", "command", "trusted", "trusted-says",
          "trusted-never")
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


def command_run(gforth, path, options):
    """(status, all that is printed) of the command itself."""
    run = subprocess.run([ROOT / "bin" / "leanforth", "elab", *options, path.name], text=True, timeout=600,
                         env=dict(os.environ, GFORTH=gforth), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return run.returncode, run.stdout


def report_lines(output, command):
    """What a reader takes for the report: after the last first line or, of JSON, after the last empty one."""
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
    if got == 0 and not fields["variant"]:
        bad += axiom_failures(lean, path, path.read_text(), report)
    return got, report, bad


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--only", action="append")
    options = parser.parse_args()
    failures, runs, parts = [], 0, sections(HERE / "modules.txt")
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        library = toolchain(options.lean) / "lib" / "lean"
        os.environ.update(LEANFORTH_SEEDS=options.seeds, LEAN_PATH=f"altered:{folder}:{library}")
        os.chdir(folder)
        compiled(options.lean, folder, parts)
        server = Server(options.gforth, folder, folder)
        for kind, name, fields, text in parts:
            if kind != "case" or options.only and name not in options.only:
                continue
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
