#!/usr/bin/env python3
"""bin/leanforth elab with workers that read the module files (docs/adr/0041-loading-with-workers.md; make test-elab-loaders).

  python3 tests/elab/elab_loaders.py --seeds DIR --lean LEAN --gforth GFORTH

Small modules are made by elab -o: a chain without a `module` header, and one with it that imports in every way (public, meta,
all). A file over each has the same report and status with 0, 1, 2 and 6 workers, by --no-kept, --kept and --final and in a list,
the same file of kept proofs, byte for byte, and the same list of what a final run rested on. Every file that Lean asks for lay
ready, and no other. So it is with a module file that is cut short, empty, missing, a folder, or damaged inside: the workers
change no error and no order of errors. While another program puts one of two good files in the other's place again and again,
each run accepts by the one or refuses by the other. Ctrl-C while the workers read ends the run; with too little memory nothing
is accepted that is not so with enough.
"""
import argparse, json, os, pathlib, re, resource, shutil, signal, subprocess, sys, tempfile, threading, time

from elab_corpus import ROOT, toolchain

WAYS = (["--no-kept"], ["--kept"], ["--final"])
MODULES = {   # in the order in which they are made
    "A": "def aa : Nat := 1\n",
    "B": "import A\ndef bb : Nat := aa\n",
    "P": "module\npublic def pp : Nat := 1\npublic meta def pm : Nat := 2\n",
    "Q": "module\npublic import P\nmeta import P\npublic def qq : Nat := pp\nprivate def hidden : Nat := 5\n",
}
FILES = {
    "plain": "import A\nimport B\ntheorem t : bb = 1 := rfl\n#eval bb\n#print axioms t\n",
    "header": "module\npublic import Q\nimport all Q\nmeta import P\ntheorem t : hidden = 5 := rfl\n#eval pm\n",
}


class Runs:
    """Runs of bin/leanforth in one folder, and what of them was not as it must be."""

    def __init__(self, options, folder):
        self.folder, self.bad, self.seeds = folder, [], str(pathlib.Path(options.seeds).resolve())
        self.lib = str(toolchain(options.lean) / "lib" / "lean")
        self.environment = {**os.environ, "GFORTH": options.gforth, "LEAN_PATH": f"{folder}:{self.lib}"}
        self.environment.pop("LEANFORTH_LOADERS", None)

    def command(self, loaders, *arguments):
        return [ROOT / "bin" / "leanforth", "elab", "--seeds", self.seeds, "--loaders", str(loaders), *arguments]

    def elab(self, loaders, *arguments, kept="kept", before=None):
        """(status, the report without its times, what was said on standard error)."""
        run = subprocess.run(self.command(loaders, *arguments), text=True, cwd=self.folder, timeout=900, preexec_fn=before,
                             env={**self.environment, "LEANFORTH_KEPT": str(self.folder / kept)}, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE)
        return run.returncode, [line for line in run.stdout.splitlines() if not line.startswith("time")], run.stderr

    def want(self, what, holds, seen=None):
        print(f"{what}: {'as wanted' if holds else 'FAILED'}", flush=True)
        if not holds:
            self.bad.append(what)
            print(f"  {seen}", flush=True)

    def alike(self, what, name, counts=(2,), ways=WAYS, status=None):
        """The same run with no worker and with each of these numbers of them."""
        for way in ways:
            for old in self.folder.glob("kept-*"):
                old.unlink()
            alone = self.elab(0, *way, f"{name}.lean", kept="kept-0")
            for count in counts:
                other = self.elab(count, *way, f"{name}.lean", kept=f"kept-{count}")
                same = [line.replace(f"kept-{count}", "kept-0") for line in other[1]] == alone[1]
                self.want(f"{what}, {name}, {way[0]}, {count} workers", same and (other[0], other[2]) == (alone[0], alone[2])
                          and status in (None, alone[0]), (alone, other))
                stores = [self.folder / "kept-0", self.folder / f"kept-{count}"]
                if stores[0].exists():
                    self.want("  the same proofs kept", stores[1].exists() and len({s.read_bytes() for s in stores}) == 1)


def damages(path):
    """(What, a call that does it) for each damage to a module file; the right one is put back by the caller."""
    whole = path.read_bytes()
    middle = len(whole) // 2 // 8 * 8
    spoiled = whole[:middle] + b"\x01\x00\x00\x00\x07\x00\x00\xff" + whole[middle + 8:]
    for what, data in (("cut short", whole[:1000]), ("half a header", whole[:40]), ("empty", b""), ("spoiled inside", spoiled)):
        yield what, lambda data=data: path.write_bytes(data)
    yield "missing", lambda: None
    yield "a folder", path.mkdir


def gone(path):
    if path.is_dir():
        path.rmdir()
    elif path.exists():
        path.unlink()


def exchanged(runs):
    """A file replaced by another good one all the time: each run is right by the one that it read."""
    path, good = runs.folder / "A.olean", runs.folder / "A.good"
    text = MODULES["A"].replace("1", "2")
    (runs.folder / "other").mkdir()
    (runs.folder / "other" / "A.lean").write_text(text)
    made = runs.elab(0, "--no-kept", "-o", "other/A.olean", "other/A.lean")
    runs.want("another A", made[0] == 0, made)
    right = runs.elab(0, "--no-kept", "plain.lean")
    shutil.copy(runs.folder / "other" / "A.olean", path)
    wrong = runs.elab(0, "--no-kept", "plain.lean")
    runs.want("by the other one it is refused", right[0] == 0 and wrong[0] == 1, (right, wrong))
    stop = threading.Event()

    def exchange():
        while not stop.is_set():
            for source in (good, runs.folder / "other" / "A.olean"):
                shutil.copy(source, runs.folder / "A.next")
                os.replace(runs.folder / "A.next", path)
                time.sleep(0.02)

    thread = threading.Thread(target=exchange)
    thread.start()
    try:
        seen = [runs.elab(2, "--no-kept", "plain.lean") for _ in range(4)]
    finally:
        stop.set()
        thread.join()
    runs.want("a file exchanged all the time", all(run[:2] in (right[:2], wrong[:2]) for run in seen), seen)
    shutil.copy(good, path)


def children(pid):
    """The process and all below it."""
    found = [pid]
    for task in pathlib.Path(f"/proc/{pid}/task").glob("*/children"):
        for child in task.read_text().split():
            found += children(int(child))
    return found


def interrupted(runs, delay):
    """Ctrl-C so many seconds after the workers are there: the run ends soon, with a status that is not 0."""
    run = subprocess.Popen(runs.command(2, "--no-kept", "large.lean"), cwd=runs.folder, env=runs.environment, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    threads, end = 1, time.time() + 120
    while threads < 3 and run.poll() is None and time.time() < end:
        try:
            threads = max(len(os.listdir(f"/proc/{pid}/task")) for pid in children(run.pid))
        except OSError:   # one of them has just ended
            pass
    time.sleep(delay)
    os.killpg(run.pid, signal.SIGINT)
    struck = time.time()
    try:
        output = run.communicate(timeout=60)
    except subprocess.TimeoutExpired:
        os.killpg(run.pid, signal.SIGKILL)
        output = run.communicate()
    took = time.time() - struck   # (all is read after 5 s and more; that it is heard after a file or two: tests/bridge/load-ahead.fs)
    runs.want(f"Ctrl-C {delay} s after two workers began", threads == 3 and run.returncode > 0 and "accepted" not in output[0]
              and took < 20, (threads, run.returncode, took, output))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        runs = Runs(options, folder)
        for module, text in MODULES.items():
            (folder / f"{module}.lean").write_text(text)
            made = runs.elab(2, "--no-kept", "-o", f"{module}.olean", f"{module}.lean")
            runs.want(f"{module} is made", made[0] == 0, made)
        for name, text in FILES.items():
            (folder / f"{name}.lean").write_text(text)
            runs.alike("whole files", name, counts=(1, 2, 6), status=0)
            ahead = {}
            for count in (0, 2):
                report = runs.elab(count, "--no-kept", "--times", "--json", f"{name}.lean")[1]
                ahead[count] = next(json.loads(line)["filesAhead"] for line in report if '"times":' in line)
            runs.want(f"each file ready is used, {name}", ahead[0] == {"ready": 0, "taken": 0}
                      and ahead[2]["ready"] == ahead[2]["taken"] > 3000, ahead)
        lists = [runs.elab(count, "--final", "--rested-on", f"rested-{count}", "header.lean") for count in (0, 2)]
        runs.want("what a final run rested on", len({(folder / f"rested-{count}").read_text() for count in (0, 2)}) == 1, lists)
        (folder / "list").write_text("plain.lean\nheader.lean\n")
        both = [runs.elab(count, "--no-kept", "--all", "list") for count in (0, 2)]
        both = [(run[0], [re.sub(r"[0-9.]+ s\b", "", line) for line in run[1]], run[2]) for run in both]
        runs.want("a list", both[0] == both[1] and both[0][0] == 0, both)
        for module, over in (("A.olean", "plain"), ("P.olean.server", "header"), ("P.ir", "header")):
            path = folder / module
            good = folder / (path.name.replace("olean", "good") if module == "A.olean" else path.name + ".good")
            shutil.copy(path, good)
            for what, damage in damages(path):
                gone(path)
                damage()
                runs.alike(f"{module} {what}", over)
                gone(path)
                shutil.copy(good, path)
        (folder / "unknown.lean").write_text("import B\nimport Unknown.Module\ntheorem t : bb = 1 := rfl\n")
        (folder / "broken.lean").write_text("import B import\ntheorem t : bb = 1 := rfl\n")
        for name in ("unknown", "broken"):
            runs.alike("a wrong header", name, ways=WAYS[:1])
        exchanged(runs)
        (folder / "large.lean").write_text("import Lean\ntheorem t : True := trivial\n")
        signal.signal(signal.SIGINT, signal.default_int_handler)   # (begun with & we ignore it, and so would what we begin)
        for delay in (0.0, 0.05, 0.2, 0.4):
            interrupted(runs, delay)
        whole = runs.elab(0, "--no-kept", "plain.lean")
        for megabytes in (1700, 2000, 2300, 2600, 3000):
            limit = lambda: resource.setrlimit(resource.RLIMIT_AS, (megabytes << 20, megabytes << 20))
            run = runs.elab(2, "--no-kept", "plain.lean", before=limit)
            runs.want(f"with {megabytes} MB", run[:2] == whole[:2] or run[0] != 0 and "accepted: 1" not in "".join(run[1]), run)
        for wrong in ("x", "-1", ""):
            runs.want(f"--loaders '{wrong}'", runs.elab(wrong, "plain.lean")[0] == 4)
        runs.environment["LEANFORTH_LOADERS"] = "many"
        runs.want("LEANFORTH_LOADERS=many", subprocess.run(
            [ROOT / "bin" / "leanforth", "elab", "--seeds", runs.seeds, "--no-kept", "plain.lean"], cwd=folder,
            env=runs.environment, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=900).returncode == 4)
    print(f"elab_loaders: {'all as wanted' if not runs.bad else f'{len(runs.bad)} FAILED'}")
    return 1 if runs.bad else 0


if __name__ == "__main__":
    sys.exit(main())
