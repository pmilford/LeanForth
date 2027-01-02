#!/usr/bin/env python3
"""bin/leanforth seeds against the seeds that LeanForth knows, byte for byte (docs/design/OWN_SEEDS.md, slice 4b-1; make test-elab-make-seeds).

  python3 tests/elab/elab_make_seeds.py --seeds DIR --lean LEAN --gforth GFORTH
  python3 tests/elab/elab_make_seeds.py --walls     only the first check below, on a made-up checkout, in no time

The module files that Lean ships are read in place; Lean does not run, and cannot: the command runs under `bwrap`, which shows it
the system's own files, Gforth, LeanForth, the seeds and the module files, and no other file of Lean's: in the main checkout, where
`.tools` with Lean and `.claude` with the worktrees lie inside LeanForth's folder, these are empty there. (Without `bwrap` that part
is NOT RUN, and said so.) The new folder's name has a space, a quote, a backslash and a letter outside ASCII. All four files are
the known ones; the JSON follows schemas/seeds-0.1.schema.json; no module counts as built here, as none has a record of LeanForth's.
A made-up checkout with both folders in it shows that, wherever this one lies. What stops it leaves nothing: a folder without Std; one with a changed byte in a file that is read first; a disk that is full.
One whole run: some minutes and about 5 GB.
"""
import argparse, hashlib, json, os, pathlib, resource, shutil, subprocess, sys, tempfile, time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402
from elab_corpus import toolchain  # noqa: E402

FILES = ("init.seed", "std.seed", "lean.seed", "seeds.index")
BESIDE = (".tools", ".claude")   # what is no part of LeanForth, but can lie in its folder
STRANGE = 'new "seeds\\ é'
SYSTEM = ("/usr", "/bin", "/lib", "/lib64", "/etc")


def digest(path):
    with open(path, "rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def shut_in(work, root, shown):
    """The command line of bwrap: the system, the checkout ROOT without what only lies in it, the folders SHOWN, and WORK to write.
    The order counts: what is shown last lies over what hides it, as Gforth does in ROOT/.tools."""
    hidden = [str(root / name) for name in BESIDE if (root / name).is_dir() and not (root / name).is_symlink()]
    return ["bwrap", "--unshare-net", "--die-with-parent", "--proc", "/proc", "--dev", "/dev",
            *(word for path in (*filter(os.path.exists, SYSTEM), str(root)) for word in ("--ro-bind", path, path)),
            *(word for path in hidden for word in ("--tmpfs", path)),
            *(word for path in shown for word in ("--ro-bind", path, path)), "--bind", str(work), str(work)]


def walls_stand(want):
    """Whether bwrap works here; in a made-up checkout the walls hide another program and another worktree, and show its Gforth."""
    if not shutil.which("bwrap") or subprocess.run(["bwrap", "--ro-bind", "/", "/", "true"], capture_output=True).returncode:
        print("NOT RUN: that no program of Lean's is in reach; there is no bwrap that works here", flush=True)
        return False
    with tempfile.TemporaryDirectory(prefix="leanforth-walls-") as name:
        top = pathlib.Path(name).resolve()
        for path in ("work", "root/src", "root/.tools/gforth/bin", "root/.tools/elan/bin", "root/.claude/worktrees/other/bin"):
            (top / path).mkdir(parents=True)
        seen = subprocess.run([*shut_in(top / "work", top / "root", [str(top / "root/.tools/gforth")]), "find", str(top / "root"), "-type", "d"],
                              capture_output=True, text=True)
        names = {str(pathlib.Path(line).relative_to(top / "root")) for line in seen.stdout.splitlines()}
        want("a checkout that holds its programs and worktrees: only its own folders and Gforth are in reach",
             names == {".", "src", ".claude", ".tools", ".tools/gforth", ".tools/gforth/bin"}, f"{sorted(names)} {seen.stderr}")
    return True


def main():
    bad = []

    def want(what, holds, more=""):
        print(f"{what}: {'as wanted' if holds else f'FAILED {more}'}", flush=True)
        if not holds:
            bad.append(what)

    if sys.argv[1:] == ["--walls"]:
        walls_stand(want)
        return 1 if bad else 0
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    seeds, library = pathlib.Path(options.seeds).resolve(), toolchain(options.lean) / "lib" / "lean"
    program = library.parents[1] / "bin" / "lean"   # (--lean can be scripts/lean-cache.py, which starts this one)
    gforth = pathlib.Path(shutil.which(options.gforth)).resolve()
    validator = schema_subset.Validator(json.loads((ROOT / "schemas" / "seeds-0.1.schema.json").read_text()))

    with tempfile.TemporaryDirectory(prefix="leanforth-seeds-") as name:
        work = pathlib.Path(name).resolve()
        environment = {"PATH": "/usr/bin:/bin",
                       "HOME": str(work), "LANG": os.environ.get("LANG", "C.UTF-8"),
                       "GFORTH": str(gforth), "LEANFORTH_SEEDS": str(seeds), "XDG_CACHE_HOME": str(work / "cache"), "TMPDIR": str(work)}
        # As machine code GFORTH is tests/support/gforth-native.sh, which starts this one.
        engines = [gforth, *(pathlib.Path(shutil.which(path)).resolve() for path in [os.environ.get("LF_NATIVE_GFORTH")] if path)]
        environment.update({"LF_NATIVE_GFORTH": str(engines[1])} if len(engines) > 1 else {})
        (work / "cache").mkdir()

        def run(source, out, before=()):
            """(status, the JSON, all that was said). Without JSON, which is a failure, nothing was told."""
            done = subprocess.run([*before, str(ROOT / "bin" / "leanforth"), "seeds", "--json", "--from", str(source), "--out", str(out)],
                                  env=environment, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=3000)
            lines = [line for line in done.stdout.splitlines() if line.startswith("{")]
            told = json.loads(lines[-1]) if lines else None
            want("  the JSON follows its schema", told is not None and not validator.errors(told), done.stdout[-600:] + done.stderr[-600:])
            return done.returncode, told or {"printed": ""}, done.stdout + done.stderr

        def nothing_left(out):
            return not out.exists() and not out.with_name(out.name + ".new").exists()

        before = []
        if walls_stand(want):
            before = shut_in(work, ROOT, [*(str(engine.parent.parent) for engine in engines), str(seeds), str(library)])
            inside = subprocess.run([*before, "sh", "-c", f"test ! -e '{program}' && test -d '{library}'"])
            want("Lean's program is out of reach, its module files are there", program.exists() and inside.returncode == 0)

        # What stops it, the short runs first.
        part = work / "without Std"
        part.mkdir()
        for entry in library.iterdir():
            if entry.name.split(".")[0] != "Std":
                (part / entry.name).symlink_to(entry)
        status, told, said = run(part, work / "a", before)
        want("a folder without Std: status 1, nothing left", status == 1 and nothing_left(work / "a") and "'Std'" in told["printed"].split(chr(92) + "n")[0], said[-600:])
        part = work / "changed"
        part.mkdir()
        for entry in library.iterdir():
            if entry.name != "Init.olean":
                (part / entry.name).symlink_to(entry)
        text = bytearray((library / "Init.olean").read_bytes())
        text[0] ^= 1
        (part / "Init.olean").write_bytes(text)
        status, told, said = run(part, work / "b", before)
        want("a module file that is none: not 0, nothing left", status != 0 and nothing_left(work / "b") and "stopped" in told, said[-600:])
        if before:
            full = work / "small"
            full.mkdir()
            status, told, said = run(library, full / "c", [*before, "--size", "20000000", "--tmpfs", str(full)])
            want("a disk that is full: status 1, and said", status == 1 and "files" not in told and "space" in told["printed"], said[-600:])

        # The whole run.
        out, begun = work / STRANGE, time.monotonic()
        status, told, said = run(library, out, before)
        took, most = time.monotonic() - begun, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
        print(f"the whole run: {took:.0f} s, its largest process {most} MB", flush=True)
        want("the whole run: status 0", status == 0, said[-1500:])
        if status == 0 and "files" in told:
            want("all four files are the known ones", [(f["name"], f["known"]) for f in told["files"]] == [(name, True) for name in FILES], told)
            for name in FILES[:3]:
                want(f"{name}: the bytes of the seed that LeanForth ran on",
                     digest(out / name) == digest(seeds / name) == next(f["sha256"] for f in told["files"] if f["name"] == name))
            with open(out / FILES[3], "rb") as index:
                want("the index: the sum told is that of its header",
                     hashlib.sha256(index.read(4096)).hexdigest() == next(f["sha256"] for f in told["files"] if f["name"] == FILES[3]))
            want("nothing else is in the folder", sorted(p.name for p in out.iterdir()) == sorted(FILES))
            want("the modules, none of them built here", told["modules"] > 2000 and told["builtHere"] == 0 and "firstNotBuiltHere" in told, told)
            want("which dumper wrote them", told["dumper"] == digest(ROOT / "scripts" / "dump_ir.lean"))
    print(f"{len(bad)} failure(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
