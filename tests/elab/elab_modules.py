#!/usr/bin/env python3
"""Files with a `module` header: bin/leanforth elab against pinned Lean (make test-elab-modules).

  python3 tests/elab/elab_modules.py --seeds DIR --lean LEAN --gforth GFORTH [--only CASE]...

modules.txt's modules are compiled by pinned Lean, its cases run by `lean` and by LeanForth in the
modules' folder, module A as AlteredParts.lean changed it when the case asks. A failure is any of:
pinned Lean's status or LeanForth's is not the case's; no line of the report starts as a "says" line
asks; the report has a "never" text; an accepted declaration's axioms are not those of Lean's
`#print axioms` (not asked of an altered module: Lean reads the axioms its parts store).
"""
import argparse, os, pathlib, re, shutil, subprocess, sys, tempfile, time

from elab_corpus import BEGIN, HERE, Server, axiom_failures, lean_run, toolchain

FIELDS = ("lean", "status", "says", "never", "variant")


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


def case_failures(server, lean, folder, path, fields):
    """(LeanForth's status, its report, what is wrong) of one case written to path."""
    lean_status, lean_text = lean_run(lean, path)
    got, report = server.run(path.name)
    wanted_lean, wanted = (int((fields[f] or ["0"])[0]) for f in ("lean", "status"))
    lines = report.split(BEGIN)[-1].splitlines()
    bad = [] if lean_status == wanted_lean else [f"pinned Lean's status is {lean_status}: {lean_text}"]
    bad += [] if got == wanted else [f"LeanForth's status is {got}, not {wanted}"]
    bad += [f"no line of the report starts with: {start}" for start in fields["says"]
            if not any(line.startswith(start) for line in lines)]
    bad += [f"the report has: {text}" for text in fields["never"] if text in "\n".join(lines)]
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
            started, runs = time.time(), runs + 1
            got, report, bad = case_failures(server, options.lean, folder, path, fields)
            print(f"{name}: status {got}, {time.time() - started:.1f} s" + (": FAILED" if bad else ""),
                  flush=True)
            if bad:
                failures.append(name)
                print("\n".join(bad) + "\n" + report)
        server.close()
    print(f"elab modules: {runs} cases, {len(failures)} failures {' '.join(failures)}")
    return 1 if failures or not runs else 0


if __name__ == "__main__":
    sys.exit(main())
