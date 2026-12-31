#!/usr/bin/env python3
"""The Forth unit tests a change reaches, on every Gforth, before the full tests: make test-hosts
(owner, 2026-12-21; TESTING_STRATEGY.md, "A change's unit tests on every Gforth").

  python3 scripts/test-hosts.py [--base REF] [--jobs N] [--timeout SECONDS] [--list]
      [--gforth PATH] [--fast PATH] [--g073 PATH] [--lean PATH]

The files are make cover-changed's (coverage.py's UnitTests): every unit test file whose require
closure holds a .fs file that differs from the merge base of REF (default main) and the working
tree, a changed test file among them. Each file runs as its own line or lines of the Makefile's
recipes (make -n), so with the stack options and variables make test gives it, on gforth, then
gforth-fast, then gforth-fast with the words of src/ as machine code (tests/support/
gforth-native.sh), then Gforth 0.7.3 (tested-tree.py's: $LF_GFORTH073), N files at once (4), each
line stopped after SECONDS (600). The first host with a failure ends the run; all of that
host's failing files are listed. When the change reaches more than 60 files, the changed test
files and one file of each folder of tests/ run first, on every host, and the rest afterwards.
tests/ratchets/hosts-excluded.ratchet names the files a host cannot run, each with its reason; they are said,
never dropped silently. In a clean worktree a line that passed on a host is kept (Passes) and does not run there
again, in any worktree, until something that it might read changes; what is reused is said. A host whose program is missing is said and left out. Exit 0: every file
passed on every host that is there; 1: a failure; 2: the check could not be made."""
import argparse
import contextlib
import functools
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import coverage  # noqa: E402  (load_script, UnitTests; it puts tests/support on the path)
import parallel_runs  # noqa: E402  (patient_run)

ROOT = coverage.ROOT
EXCLUDED = "tests/ratchets/hosts-excluded.ratchet"
# (the name printed, the name in tests/ratchets/hosts-excluded.ratchet), in the order they run.
HOSTS = (("gforth", "gforth"), ("gforth-fast", "fast"), ("machine code", "native"), ("Gforth 0.7.3", "073"))
WIDE = 60
TAIL = 8


class Refused(Exception):
    pass


def excluded(text, known):
    """{(file, host): reason} of the lines "FILE HOST REASON" of TEXT; KNOWN is the unit test
    files. A row without a reason, for no host or for no unit test file (for native: no file at all) is refused: a stale row
    would hide nothing and say it hid something."""
    rows = {}
    for number, line in enumerate(text.splitlines(), 1):
        fields = line.split(None, 2)
        if not fields or fields[0].startswith("#"):
            continue
        where = f"{EXCLUDED}:{number}"
        if len(fields) < 3:
            raise Refused(f"{where}: a row is FILE HOST REASON")
        name, host, reason = fields
        if host not in [key for _, key in HOSTS]:
            raise Refused(f"{where}: no host {host}: one of {' '.join(key for _, key in HOSTS)}")
        # (A Forth file that a test program runs has a native row too: gforth-native.sh reads the table.)
        if name not in known and not (host == "native" and (ROOT / name).is_file()):
            raise Refused(f"{where}: {name} is no unit test file of make test")
        rows[name, host] = reason.strip()
    return rows


def lines_of(recipes, named):
    """{recipe line: the files NAMED(line) it names}, continuation lines joined, in order."""
    found = {}
    for text in recipes:
        for line in text.replace("\\\n", " ").splitlines():
            names = named(line)
            if names:
                found.setdefault(line, set()).update(names)
    return found


def waves(chosen, changed, weight):
    """CHOSEN (unit test files) as the lists to run one after the other: all of them, or, above
    WIDE, first the CHANGED ones and the one file of each folder of tests/ (tests/front with
    everything below it: each tactic has a folder) that WEIGHT puts highest, then the rest."""
    if len(chosen) <= WIDE:
        return [sorted(chosen)] if chosen else []
    best = {}
    for name in sorted(chosen):
        folder = "/".join(name.split("/")[:2])
        if folder not in best or weight(name) > weight(best[folder]):
            best[folder] = name
    first = sorted(set(best.values()) | (set(chosen) & set(changed)))
    rest = sorted(set(chosen) - set(first))
    return [wave for wave in (first, rest) if wave]


def run_line(line, env, timeout):
    """(exit status, "timeout" or "not started", output) of one recipe line, as make's shell runs
    it. A line that could not be started (the process limit) is a failure, never a pass."""
    try:
        run = parallel_runs.patient_run(["/bin/sh", "-c", line], cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", ""
    except OSError as why:
        return "not started", str(why)
    status = "timeout" if run.returncode in (124, 137) else run.returncode
    return status, (run.stdout + run.stderr).decode("utf-8", "replace")


def run_host(files, lines, env, jobs, timeout):
    """[(file, status, output)] of the lines of FILES that failed, JOBS at a time."""
    todo = [(line, sorted(names & set(files))) for line, names in lines.items() if names & set(files)]
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        # The line's own "timeout SECONDS" stops it; the margin is for a line without one.
        done = list(pool.map(lambda item: run_line(item[0], env, timeout + 30), todo))
    return [(" ".join(names), status, output)
            for (_, names), (status, output) in zip(todo, done) if status != 0]


class Passes:
    """The recipe lines that passed on a host, a file each in hosts/ beside scripts/tested-tree.py's records. Its name is
    the digest of the line, the host and its version, the environment, the seeds and programs outside the tree, and every
    file that the line might read (test-tier.py's Inputs); it holds what the folders listed during the run had in them, and
    every other file that was opened while the host's lines ran, whichever opened it: these must be the same too. Nothing is reused or kept in a worktree with changes, for a
    line whose inputs cannot be known, or when the watch did not see all (scripts/reads.py)."""

    def __init__(self, tier, tested, hosts):
        self.tier, self.tested, self.start = tier, tested, tested.tree()
        self.clean, self.inputs = not tested.dirty(), None
        self.folder = Path(os.path.abspath(tested.tested_dir())).parent / "hosts"
        if self.clean:
            world = tested.Make().world({"GFORTH": hosts[0][2]} if hosts else {})
            self.world = [world["environment"], world["outside"]]
            self.versions = {key: tested.version(path) for _, key, path in hosts}
            self.inputs = tier.Inputs()

    def files(self, line, key):
        """The files LINE might read on host KEY, or None when that cannot be known."""
        text = self.inputs.normal(line)
        files, reasons = self.inputs.files(self.tier.changed_tests.named_files(text))
        if reasons or not self.versions[key] or any(rule.search(text) for rule, _ in self.tier.changed_tests.UNRESOLVED):
            return None
        return files | (set(self.tier.EVERY_START) & set(self.inputs.tracked)) | (self.inputs.code_files() if key == "native" else set())

    def path(self, line, key, files):
        return self.folder / (self.tier.digest_of("host line 3", self.inputs.normal(line), key, self.versions[key],
                                                  self.world, self.inputs.global_text, self.asked_for(line, files),
                                                  self.inputs.blobs(files)) + ".json")

    def asked_for(self, line, files):
        """The names of all tracked files when LINE or one of FILES asks for files that may not be there, else none."""
        if any(map(self.asks, files)) or self.tested.ASKS.search(line):
            return sorted(self.inputs.tracked)
        return []

    @functools.lru_cache(None)
    def asks(self, path):
        return path not in self.tested.ASKS_ELSEWHERE and self.inputs.matches(path, self.tested.ASKS)

    def entries(self, folder):
        """What git tracks directly in FOLDER, folders too."""
        top = folder + "/" if folder else ""
        return sorted({p[len(top):].split("/")[0] for p in self.inputs.tracked if p.startswith(top)})

    def counts(self, line, key):
        """Whether LINE has passed on host KEY with the same inputs."""
        files = self.clean and self.files(line, key)
        if not files:
            return False
        try:
            kept = json.loads(self.path(line, key, files).read_text(encoding="utf-8"))
            return all(self.entries(folder) == names for folder, names in kept["listed"].items()) and \
                all(self.inputs.tracked.get(path) == blob for path, blob in kept["also"].items())
        except (OSError, ValueError, KeyError, AttributeError):   # none, or one that says too little
            return False

    def keep(self, lines, key, seen):
        """Record LINES, which passed on host KEY while the watch SEEN (scripts/reads.py) looked on."""
        if not self.clean or not lines or self.tested.tree() != self.start or self.tested.dirty():
            return
        might = {line: self.files(line, key) for line in lines}
        unknown = sum(files is None for files in might.values())
        if unknown:
            print(f"  {unknown} line(s) not kept: what they read cannot be known")
        if not seen.known:
            print(f"  passes not kept: {'; '.join(seen.why)}")
            return
        self.folder.mkdir(parents=True, exist_ok=True)
        listed = {folder: self.entries(folder) for folder in sorted(seen.folders)}
        for line, files in might.items():
            if files:
                also = {name: self.inputs.tracked[name] for name in sorted(seen.files - files)}
                path = self.path(line, key, files)
                fresh = path.with_suffix(f".{os.getpid()}")
                fresh.write_text(json.dumps({"line": self.inputs.normal(line), "host": key, "tree": self.start,
                                             "date": self.tested.now(), "listed": listed, "also": also}), encoding="utf-8")
                os.replace(fresh, path)


def report_failures(failed):
    for name, status, output in failed:
        why = {"timeout": "time limit", "not started": "not started"}.get(status, f"exit {status}")
        print(f"  FAIL {name} ({why})")
        for line in parallel_runs.last_lines(output, TAIL):
            print(f"       {line[:200]}")


def programs(args, tested):
    """[(label, key, path)] of the hosts whose program is there; the others are said."""
    paths = {"gforth": args.gforth, "fast": args.fast or os.path.join(os.path.dirname(args.gforth), "gforth-fast"),
             "native": str(ROOT / "tests/support/gforth-native.sh"),
             "073": args.g073 or tested.gforth073()}
    os.environ["LF_NATIVE_GFORTH"] = os.path.abspath(paths["fast"])
    found = []
    for label, key in HOSTS:
        if os.path.isfile(paths[key]) and os.access(paths[key], os.X_OK):
            found.append((label, key, os.path.abspath(paths[key])))
        else:
            print(f"test-hosts: {label} left out: no program {paths[key]}"
                  + (" (LF_GFORTH073= names another)" if key == "073" else ""))
    return found


def plan(args, tier):
    """(changed files, unit tests of the tree, the files each wave runs)."""
    tests = coverage.UnitTests(tier, [f"GFORTH={args.gforth}", f"LEAN={args.lean}",
                                      f"TEST_TIMEOUT={args.timeout}"])
    changed = tier.changed_tests.changed_files(args.base)
    forth = [name for name in changed if name.endswith(".fs") and os.path.isfile(name)]
    loading = {name: set(tests.loading(name)) for name in forth}
    for name in forth:
        if name.startswith("src/") and not loading[name]:
            print(f"test-hosts: no unit test file loads {name} (make cover-changed fails on that)")
    chosen = set().union(*loading.values()) if loading else set()

    def weight(test):
        return sum(test in files for files in loading.values()), len(tests.closure[test])
    print(f"test-hosts: {len(forth)} changed Forth file(s) since {args.base} reach "
          f"{len(chosen)} unit test file(s)")
    return tests, waves(chosen, forth, weight)


def check(args):
    tier = coverage.load_script("test-tier.py")
    tests, todo = plan(args, tier)
    table = ROOT / EXCLUDED
    skip = excluded(table.read_text(encoding="utf-8") if table.is_file() else "", set(tests.files))
    if args.list:
        for number, wave in enumerate(todo, 1):
            print(f"wave {number}: {' '.join(wave)}")
        return 0
    if not todo:
        return 0
    lines = lines_of(tests.recipes, lambda line: tier.changed_tests.named_files(line) & set(tests.files))
    tested, reads = coverage.load_script("tested-tree.py"), coverage.load_script("reads.py")
    hosts, started = programs(args, tested), time.time()
    passes = Passes(tier, tested, hosts)
    for number, wave in enumerate(todo, 1):
        for label, key, path in hosts:
            for name in wave:
                if (name, key) in skip:
                    print(f"  not run on {label}: {name}: {skip[name, key]}")
            files = [name for name in wave if (name, key) not in skip]
            env = dict(tier.changed_tests.make_env(), LEANFORTH_GFORTH=path, LEANFORTH_LEAN=args.lean)
            began = time.time()
            mine = {line: names & set(files) for line, names in lines.items() if names & set(files)}
            again = {line: names for line, names in mine.items() if not passes.counts(line, key)}
            with reads.Watch(".") if passes.clean and again else contextlib.nullcontext() as seen:
                failed = run_host(files, again, env, args.jobs, args.timeout)
            bad = {name for names, _, _ in failed for name in names.split()}
            if seen:
                passes.keep([line for line, names in again.items() if not names & bad], key, seen)
            part = f", wave {number} of {len(todo)}" if len(todo) > 1 else ""
            kept = f", {len(mine) - len(again)} of {len(mine)} lines passed before" if len(again) < len(mine) else ""
            print(f"{label}{part}: {len(files)} file(s), {len(failed)} failed, {time.time() - began:.0f} s{kept}",
                  flush=True)
            if failed:
                report_failures(failed)
                print(f"test-hosts: FAILED on {label} after {time.time() - started:.0f} s: "
                      + " ".join(name for name, _, _ in failed))
                return 1
    print(f"test-hosts: passed on {', '.join(label for label, _, _ in hosts)} in {time.time() - started:.0f} s")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="main")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--list", action="store_true", help="print the files of each wave and run nothing")
    parser.add_argument("--gforth", default=os.environ.get("LEANFORTH_GFORTH") or "gforth")
    parser.add_argument("--fast")
    parser.add_argument("--g073")
    parser.add_argument("--lean", default=os.environ.get("LEANFORTH_LEAN") or "lean")
    args = parser.parse_args(argv)
    os.chdir(ROOT)
    try:
        return check(args)
    except (Refused, OSError, subprocess.CalledProcessError) as why:
        print(f"test-hosts: {why}")
        return 2


if __name__ == "__main__":
    sys.exit(main())
