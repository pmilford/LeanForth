#!/usr/bin/env python3
"""The corpus of bin/leanforth elab against pinned Lean (make test-elab SEED=DIR).

  python3 tests/elab/elab_corpus.py --seeds DIR --lean LEAN --gforth GFORTH [--fast FAST]
      [--only NAME]... [--part I/N]

Each file of corpus.txt is run by `lean` and by LeanForth (elab-server.fs: the command's own words,
the seeds loaded once), and so is its wrong twin. --part 2/3 takes the second of every three files, so
that three runs side by side cover the corpus. A failure is any of:
  - pinned Lean does not end the file with 0 (or the N of its "lean N" line), or accepts the twin
    (the corpus itself is wrong);
  - with --fast, a gforth-fast: what a second server prints that runs LeanForth's words as machine code,
    as the command does there, is not the same, byte for byte;
  - for a file with "same-output", LeanForth prints before its report other text than Lean;
  - LeanForth's status is not the file's, or a twin's is 0;
  - a file with `sorry` or an axiom does not give 6 with --strict-axioms;
  - no line of its report starts as a "says" line of the file asks, or the report has the text of a
    "never" line;
  - a declaration's axioms differ from Lean's `#print axioms`;
  - for the files of CLOSURES, the imported constants checked are not those pinned leanexport
    writes for the file's theorems, name by name.
It ends with the count of the files by what LeanForth said: accepted as Lean, not supported yet (by
cause), and different from Lean on purpose (sorry, an axiom, a false import).
"""
import argparse, collections, ctypes, difflib, json, os, pathlib, re, resource, signal, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CLOSURES = ["term", "definition", "kernel-decide", "decide", "induction", "omega", "simp-lists",
            "grind", "classical", "arithmetic"]
BEGIN = "\n---- LeanForth's report ----\n"
RUN_LIMIT = 2400  # seconds for one file: the longest took 945 on a busy machine (2026-12-22)
OVER_LIMIT = -1
CHILD_SUBREAPER = 36  # prctl: orphans of the server's runs are this process's to reap


Case = collections.namedtuple("Case", "name status cause lean options same_output said never text twin")


def corpus(path):
    """The files of a corpus: each a Case, its twin a text or None."""
    files = []
    for part in re.split(r"(?m)^=== ", path.read_text())[1:]:
        name, body = part.split("\n", 1)
        status, cause, lean, twin, options, said, never, lines = 0, None, 0, None, [], [], [], []
        same_output = False
        for line in body.splitlines():
            if line.startswith("status "):
                status, cause = int(line[7]), line[9:]
            elif line.startswith("lean "):
                lean = int(line[5:])
            elif line.startswith("options "):
                options = line[8:].split()
            elif line == "same-output":
                same_output = True
            elif line.startswith("says "):
                said.append(line[5:])
            elif line.startswith("never "):
                never.append(line[6:])
            elif line.startswith("twin "):
                twin = line[5:].split(" => ")
            else:
                lines.append(line)
        text = "\n".join(lines) + "\n"
        if twin and (len(twin) != 2 or text.count(twin[0]) != 1):
            raise SystemExit(f"{name}: a twin line replaces one text found once")
        files.append(Case(name, status, cause, lean, options, same_output, said, never, text,
                          twin and text.replace(*twin)))
    return files


def children(pid):
    """The process ids of pid's children (Linux's /proc)."""
    return [int(child) for child in pathlib.Path(f"/proc/{pid}/task/{pid}/children").read_text().split()]


def ended_children(pid, patience=1):
    """The children of process pid that have ended and that it does not collect: still there when looked
    at for `patience` seconds, as one that ends is there for a moment in any case."""
    def ended(child):
        try:
            return pathlib.Path(f"/proc/{child}/stat").read_text().rsplit(")", 1)[1].split()[0] == "Z"
        except (FileNotFoundError, ProcessLookupError):  # collected since
            return False
    deadline = time.monotonic() + patience
    left = [child for child in children(pid) if ended(child)]
    while left and time.monotonic() < deadline:
        time.sleep(0.05)
        left = [child for child in left if ended(child)]
    return left


class Server:
    """elab-server.fs: one file elaborated at a time, each in a process of its own, which is ended
    after LIMIT seconds."""
    servers = set()   # the process ids of all: none of them is a run

    def __init__(self, gforth, folder, cwd=ROOT, script=HERE / "elab-server.fs", limit=RUN_LIMIT, **environment):
        self.limit = limit
        # The server's own folder, with its C function; Gforth wants the slash at the end.
        compiled = pathlib.Path(tempfile.mkdtemp(dir=folder, prefix="server"))
        ctypes.CDLL(None).prctl(CHILD_SUBREAPER, 1, 0, 0, 0)
        self.out = open(compiled / "server.out", "ab+")
        self.process = subprocess.Popen(
            [gforth, *"-m 1G -d 64M -r 128M -l 64M".split(), str(script)],
            stdin=subprocess.PIPE, stdout=self.out, stderr=self.out, cwd=cwd,
            env=dict(os.environ, libccnameddir=f"{compiled}/", **environment))
        self.servers.add(self.process.pid)
        # Each run inherits it and counts from 0: one that loops ends, also when this script is gone.
        resource.prlimit(self.process.pid, resource.RLIMIT_CPU, (limit + 60, limit + 60))
        while "ready\n" not in self.since(0):
            if self.process.poll() is not None:
                raise SystemExit("the server ended: " + self.since(0))
            time.sleep(0.2)

    def since(self, offset):
        self.out.seek(offset)
        return self.out.read().decode(errors="replace")

    def run(self, line):
        """(status, text) of one file; the statuses are the command's own, 0 to 7, and OVER_LIMIT for a run
        that did not end in time, which its text says."""
        offset = self.out.seek(0, os.SEEK_END)
        self.process.stdin.write(f"{line}\n".encode())
        self.process.stdin.flush()
        deadline = time.monotonic() + self.limit
        while not (ended := os.waitpid(-1, os.WNOHANG))[0]:
            if time.monotonic() > deadline:
                return OVER_LIMIT, self.since(offset) + self.stopped()
            time.sleep(0.02)
        code = os.waitstatus_to_exitcode(ended[1])
        if ended[0] in self.servers:
            self.process.returncode = code
            raise SystemExit("the server ended: " + self.since(offset))
        return code - 100, self.since(offset)

    def stopped(self):
        """The run ended by force; what is said of it."""
        runs = [pid for pid in children(os.getpid()) if pid not in self.servers]
        for pid in runs:
            os.kill(pid, signal.SIGKILL)
            os.waitpid(pid, 0)
        return f"\nthe run did not end in {self.limit} s: {len(runs)} process(es) stopped\n"

    def close(self):
        left = ended_children(self.process.pid)
        self.process.stdin.close()
        self.process.wait()
        self.out.close()
        if left:
            raise SystemExit(f"the server left {len(left)} ended processes uncollected")


def lean_run(lean, path, *options):
    run = subprocess.run([lean, *options, path], capture_output=True, text=True, timeout=120)
    return run.returncode, run.stdout + run.stderr


ACCEPTED = re.compile(r"^(.+?): accepted(?:; axioms: |; NOT PROVED: depends on )([^;]*)(?:; also on ([^;]*))?;",
                      re.M)
LINE = re.compile(r"^(.+?): accepted; (.*)", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def well_placed(line):
    """The allowed axioms, and they alone, stand after `axioms:` and `also on`."""
    parts = [re.search(rf"(?:^|; ){word} ([^;]*);", line)
             for word in ("axioms:", "NOT PROVED: depends on", "also on")]
    proved, unproved, also = [set(m[1].split(", ")) if m else set() for m in parts]
    return proved <= ALLOWED | {"none"} and also <= ALLOWED and not unproved & (ALLOWED | {"none"})


def quoted(name):
    """A name of the report, which escapes it as JSON does, as Lean's parser reads it, whatever its
    parts: each but a number in «»."""
    name = json.loads(f'"{name}"')
    return name if "«" in name else ".".join(p if p.isdigit() else f"«{p}»" for p in name.split("."))


def unprefixed(name):
    """A name of Lean's answer as a report has it: without «», and a private one (every declaration of
    a `module` file not `public` is one) without its prefix."""
    return re.sub(r"^_private\.\w+\.0\.", "", re.sub("[«»]", "", name))


def axiom_failures(lean, path, text, report, options=()):
    """The declarations whose axioms Lean's #print axioms gives otherwise, and the report's lines of
    accepted ones that cannot be read, so that none is passed over without a word."""
    listed = [(n, set() if a == "none" else set(a.split(", ")) | set(also.split(", ") if also else ()))
              for n, a, also in ACCEPTED.findall(report) if n != "example" and "private" not in text]
    path.write_text(text + "".join(f"#print axioms {quoted(n)}\n" for n, _ in listed))
    status, output = lean_run(lean, path, *options)
    output = re.sub("«[^»]*»", lambda part: json.dumps(part[0], ensure_ascii=False)[1:-1], output)
    lean_axioms = {}
    for name, body in re.findall(r"'(.+?)' depends on axioms: \[([^\]]*)\]", output):
        lean_axioms[unprefixed(name)] = {a.strip() for a in body.split(",")}
    for name in re.findall(r"'(.+?)' does not depend on any axioms", output):
        lean_axioms[unprefixed(name)] = set()
    unanswered = any(unprefixed(n) not in lean_axioms for n, _ in listed)
    return [f"asked for the axioms, Lean ended with status {status} and said: {output}"] * unanswered + \
        [f"axioms of {n}: LeanForth {sorted(a)}, Lean {sorted(lean_axioms.get(unprefixed(n), {'?'}))}"
            for n, a in listed if a != lean_axioms.get(unprefixed(n))] + \
        [f"an axiom under the wrong heading: {n}: accepted; {line}"
         for n, line in LINE.findall(report) if not well_placed(line)] + \
        [f"a line that cannot be compared: {line}" for line in report.split(BEGIN)[-1].splitlines()
         if ": accepted" in line and not ACCEPTED.match(line)]


def toolchain(lean):
    """Lean's own folder: `lean` may be the Makefile's caching script, which lies elsewhere."""
    return pathlib.Path(subprocess.run([lean, "--print-prefix"], check=True, capture_output=True,
                                       text=True).stdout.strip())


def exported(lean, folder, path, names):
    """The constants pinned leanexport writes for the theorems named, by name."""
    subprocess.run([lean, "-DwarningAsError=true", "-o", "Test.olean", path.name], check=True,
                   capture_output=True, cwd=folder)
    tool = toolchain(lean) / "bin" / "leanexport"
    environment = dict(os.environ, LEAN_PATH=f"{folder}:{os.environ['LEAN_PATH']}",
                       PATH=f"{tool.parent}:{os.environ['PATH']}")
    text = subprocess.run([tool, "Test", "--", *names], check=True, capture_output=True, text=True,
                          env=environment).stdout
    parts, found = {0: ""}, set()
    for line in map(json.loads, text.splitlines()):
        for kind in {"str", "num"} & line.keys():
            pre = parts[line[kind]["pre"]]
            parts[line["in"]] = f"{pre}." * bool(pre) + str(line[kind].get("str", line[kind].get("i")))
        for kind in {"axiom", "def", "thm", "opaque", "quot"} & line.keys():
            found.add(parts[line[kind]["name"]])
        for group in line.get("inductive", {}).values():
            found.update(parts[member["name"]] for member in group)
    return found


def closure_failures(lean, folder, path, report):
    """The imported constants checked against pinned leanexport's closure. The session's base (Eq
    and the quotient) is always checked."""
    own = {n for n, *_ in ACCEPTED.findall(report)}
    checked = set(re.findall(r"(?m)^checked (.*)$", report))
    theorems = own - {"example"}
    wanted = {n for n in exported(lean, folder, path, sorted(theorems))
              if n not in own and not any(n.startswith(f"{t}._") for t in theorems)}
    base = {"Eq", "Eq.refl", "Eq.rec", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"}
    missing, extra = wanted - checked, checked - wanted - base
    print(f"  closure: {len(wanted)} constants, {len(missing)} missing, {len(extra)} more")
    return [f"{word}: {sorted(names)[:20]}" for word, names in
            (("in leanexport's closure, not checked", missing), ("checked, not in it", extra)) if names]


def part(text):
    """The slice of the files that part I of N takes: every N-th from the I-th on."""
    which, _, parts = text.partition("/")
    if not (which.isdigit() and parts.isdigit() and 1 <= int(which) <= int(parts)):
        raise argparse.ArgumentTypeError(f"{text}: I/N, with I from 1 to N")
    return slice(int(which) - 1, None, int(parts))


def known(only, names):
    """The names given with --only, none of them unknown: a part of the tests that names a case which is gone fails."""
    if gone := sorted(set(only or ()) - set(names)):
        raise SystemExit(f"--only: there is no {', '.join(gone)}")
    return only


def as_forth(run):
    """A run's status and report, whose last line may name either way of the checker (checker-translated?, ADR 0034)."""
    return run[0], re.sub("the checker ran as machine code; .*", "the checker ran as Forth", run[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--fast")
    parser.add_argument("--only", action="append")
    parser.add_argument("--part", type=part, default=slice(None), metavar="I/N")
    options = parser.parse_args()
    known(options.only, [case.name for case in corpus(HERE / "corpus.txt")])
    lean_path = toolchain(options.lean) / "lib" / "lean"
    os.environ.update(LEANFORTH_SEEDS=options.seeds, LEAN_PATH=str(lean_path))
    failures, runs, verdicts = [], 0, collections.Counter()
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        os.environ["LEAN_PATH"] = f"{folder}:{lean_path}"
        subprocess.run([options.lean, "--run", HERE / "BadModules.lean", folder], check=True)
        server = Server(options.gforth, folder)
        # Through the wrapper too, if the other server is: it holds back what goes to stderr.
        wrapped = pathlib.Path(options.gforth).name == "gforth-strict.sh"
        machine = options.fast and Server(options.gforth if wrapped else options.fast, folder,
                                          LF_MACHINE_CODE="1", LEANFORTH_GFORTH=options.fast)
        for case in corpus(HERE / "corpus.txt")[options.part]:
            name, status, cause, text = case.name, case.status, case.cause, case.text
            if options.only and name not in options.only:
                continue
            defines = "".join(f"{option} " for option in case.options)
            for kind, content in (("file", text), ("twin", case.twin)):
                if content is None:
                    continue
                path = folder / "Test.lean"
                path.write_text(content)
                lean_status, lean_text = lean_run(options.lean, path, *case.options)
                started = time.time()
                names = kind == "file" and name in CLOSURES
                line = defines + ("names " if names else "") + str(path)
                got, report = server.run(line)
                runs += 1
                bad = []
                fast = machine.run(line) if machine else (got, report)
                if machine and "the checker ran as Forth" in fast[1]:
                    bad.append("the server on machine code ran as Forth")
                other = as_forth(fast)
                if other != (got, report):
                    bad.append("the run on machine code prints otherwise: "
                               f"{other[0]}, " + "\n".join(difflib.unified_diff(report.split("\n"), other[1].split("\n"), lineterm="", n=0)))
                if lean_status != case.lean if kind == "file" else lean_status == 0:
                    bad.append(f"pinned Lean's status is {lean_status}: {lean_text}")
                if case.same_output and kind == "file" and report.split(BEGIN)[0] != lean_text:
                    bad.append(f"Lean prints otherwise: {lean_text}")
                if got != status if kind == "file" else got not in (1, 2):
                    bad.append(f"LeanForth's status is {got}")
                if kind == "file":
                    lines = report.split(BEGIN)[-1].splitlines()
                    bad += [f"no line of the report starts with: {start}" for start in case.said
                            if not any(line.startswith(start) for line in lines)]
                    bad += [f"the report has: {text}" for text in case.never if text in "\n".join(lines)]
                    verdicts[cause or "accepted as Lean"] += 1
                if kind == "file" and cause in ("sorry", "axiom"):
                    strict, _ = server.run(f"{defines}strict {path}")
                    runs += 1
                    if strict != 6 or "NOT PROVED" not in report:
                        bad.append(f"with --strict-axioms the status is {strict}, not 6")
                if names and got == 0:
                    bad += closure_failures(options.lean, folder, path, report)
                if kind == "file" and got == 0:
                    bad += axiom_failures(options.lean, path, text, report, case.options)
                print(f"{name} {kind}: status {got}, {time.time() - started:.1f} s"
                      + (": FAILED" if bad else ""), flush=True)
                if bad:
                    failures.append(name)
                    print("\n".join(bad) + "\n" + report)
        for each in filter(None, (server, machine)):
            each.close()
    print("files: " + "; ".join(f"{n} {cause}" for cause, n in verdicts.most_common()))
    print(f"elab corpus: {runs} runs, {len(failures)} failures {' '.join(failures)}")
    return 1 if failures or not runs else 0


if __name__ == "__main__":
    sys.exit(main())
