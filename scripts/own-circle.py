#!/usr/bin/env python3
"""The circle of docs/design/OWN_CIRCLE.md, section 2: Lean's library built by LeanForth from its sources, the seeds made from
those files, and both once more from the new seeds.

  python3 scripts/own-circle.py OUT --seeds DIR --lean LEAN --gforth GFORTH [--leans DIR] [--until STEP] [--jobs N]
      [--max-seconds N] [--max-memory MB] [--free MB]

The steps, each under `bwrap`, which shows it the system, Gforth, LeanForth, the source texts, what the step starts from and its
own folder below OUT, and no other file of the toolchain:
  b1  build Init Std Lean --as-stage0      on the known seeds: every part is the shipped one
  s1  seeds from b1                        the known seeds again, the index too
  b2  build Init Std Lean                  on s1: differs from b1 in the modules of --leans alone, with the bytes there
  c2  check --olean Lean --session         on b2, from nothing: every constant accepted, sorryAx alone NOT PROVED
  s2  seeds from b2                        on s1: differs in no other module
  b3  build Init Std Lean --own-seeds s2   the files of b2
  s3  seeds from b3 --own-seeds s2         the seeds s2
--leans: the parts that pinned Lean itself writes other than the shipped ones, as MODULE.PART (Lean.Elab.App.olean); a module
with one file there has all its parts there. Lean's shipped files are read by this script alone, before the first step.

A run goes on where one was stopped. OUT/steps.jsonl has a line a step. A step is not run again when its line, made again from
the disk (LeanForth's files, Gforth's program, images and library, the source texts, seeds, options, --leans, every file that the
step wrote or said), is the same; but what must come out is asked again each time. Exit status: 0 all as wanted, 1 not, 2 not
run: something is missing, or Lean's shipped files lie where a step could see them. Run it from a checkout that nobody edits: of
that the steps see src, bin and scripts, and these three are summed whole.
"""
import argparse, hashlib, json, os, pathlib, shutil, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parents[1]
OURS = ("src", "bin", "scripts")   # what a step is shown of LeanForth, and what its line has the sum of
sys.path.insert(0, str(ROOT / "scripts"))
sys.dont_write_bytecode = True     # (else this program itself could change that sum)
from seed_compare import seeds_compared  # noqa: E402

PARTS = ("olean", "olean.server", "olean.private", "ir.sig", "ir")
SEEDS = ("init.seed", "std.seed", "lean.seed", "seeds.index")
SYSTEM = ("/usr", "/bin", "/lib", "/lib64", "/etc")
LIBRARIES = ("Init", "Std", "Lean")
# As Lean's own build gives them for its library (src/lakefile.toml).
OPTIONS = ("interpreter.prefer_native=false", "pp.rawOnError=true", "internal.parseQuotWithCurrentStage=true",
           "linter.coreInternal=true")
STEPS = ("b1", "s1", "b2", "c2", "s2", "b3", "s3")


def digest(path):
    with open(path, "rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def digests(folder, names):
    return {str(name): digest(folder / name) for name in names}


def one_sum(sums):
    """One SHA-256 over names and their sums."""
    return hashlib.sha256(json.dumps(sums, sort_keys=True).encode()).hexdigest()


def files_below(folder, tops):
    return sorted(path.relative_to(folder) for top in tops for path in (folder / top).rglob("*") if path.is_file())


def module_files(folder):
    """The parts of the three libraries below that folder, by their names there."""
    tops = [folder / f"{top}.{part}" for top in LIBRARIES for part in PARTS]
    below = (path for top in LIBRARIES for path in (folder / top).rglob("*") if path.name.split(".", 1)[-1] in PARTS)
    return sorted(path.relative_to(folder) for path in [*tops, *below] if path.is_file())


def module_of(file):
    return ".".join(pathlib.Path(file).with_name(pathlib.Path(file).name.split(".")[0]).parts)


class Circle:
    def __init__(self, options):
        self.options, self.out = options, pathlib.Path(options.out).resolve()
        self.known, self.gforth = pathlib.Path(options.seeds).resolve(), pathlib.Path(shutil.which(options.gforth)).resolve()
        toolchain = pathlib.Path(options.lean).resolve().parents[1]
        self.sources, self.shipped_in = toolchain / "src" / "lean", toolchain / "lib" / "lean"
        self.log = self.out / "steps.jsonl"
        for name in ("cache", "home"):
            (self.out / name).mkdir(parents=True, exist_ok=True)
        self.lines = [json.loads(line) for line in self.whole_lines()]
        self.leans = {}
        for path in sorted(pathlib.Path(options.leans).iterdir()) if options.leans else ():
            module, part = next((path.name[:-len(end) - 1], end) for end in sorted(PARTS + ("ilean",), key=len, reverse=True)
                                if path.name.endswith("." + end))
            if part != "ilean":
                self.leans[f"{module.replace('.', '/')}.{part}"] = digest(path)

    def whole_lines(self):
        """Those of an earlier run; one that was cut while it was written is taken away: its step is run again."""
        text = self.log.read_text() if self.log.exists() else ""
        whole = text[:text.rfind("\n") + 1]
        if whole != text:
            self.log.write_text(whole)
        return whole.splitlines()

    # ---- What each step runs, and starts from.
    def step(self, name):
        """(the command's words behind the program, the seeds, the folders shown beside)"""
        kind, k = name[0], int(name[1])
        seeds = self.known if k == 1 else self.out / ("s1" if k == 2 else "s2")
        chosen = ("--own-seeds" if k == 3 else "--seeds", str(seeds))
        built, limits = self.out / f"b{k}", self.options
        if kind == "b":
            words = ["build", *LIBRARIES, *chosen, "--source", str(self.sources), "-o", str(built), "--json", "--jobs", str(limits.jobs),
                     *(["--as-stage0"] if k == 1 else []), *(word for option in OPTIONS for word in ("-D", option))]
            for limit in ("max_seconds", "max_memory", "free"):
                if getattr(limits, limit):
                    words += [f"--{limit.replace('_', '-')}", str(getattr(limits, limit))]
            return words, seeds, [self.sources]
        if kind == "s":
            return ["seeds", *chosen, "--json", "--from", str(built), "--out", str(self.out / name)], seeds, [built]
        return ["check", "--olean", "Lean", "--lean-path", str(built), "--session"], seeds, [built]

    def always_shown(self):
        return [*(path for path in map(pathlib.Path, SYSTEM) if path.exists()), self.gforth.parent.parent, *(ROOT / top for top in OURS)]

    def leans_files_in_reach(self):
        """The folder that a step would be shown and that holds Lean's shipped files, or lies among them; else None."""
        there = self.shipped_in.resolve()
        shown = [path.resolve() for path in (*self.always_shown(), self.sources, self.known, self.out)]
        return next((path for path in shown if path == there or path in there.parents or there in path.parents), None)

    def shut_in(self, writes, shows):
        if self.options.open:
            return []
        shown = list(map(str, (*self.always_shown(), *shows)))
        wrote = [str(path) for path in (*writes, self.out / "cache", self.out / "home")]
        return ["bwrap", "--unshare-net", "--die-with-parent", "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
                *(word for path in shown for word in ("--ro-bind", path, path)),
                *(word for path in wrote for word in ("--bind", path, path))]

    def key(self, name):
        """What the step rests on, as it is on the disk now."""
        words, seeds, _ = self.step(name)
        gforth = self.gforth.parent.parent
        start = digests(self.sources, self.texts()) if name[0] == "b" else self.written(f"b{name[1]}")
        engine = [path.relative_to(gforth) for path in (self.gforth, *sorted((gforth / "lib").glob("libgforth*.so*")))]
        return {"step": name, "words": words, "shutIn": not self.options.open,
                "leanforth": one_sum(digests(ROOT, files_below(ROOT, OURS))),
                "gforth": one_sum(digests(gforth, [*engine, *files_below(gforth, ("lib/gforth", "share/gforth"))])),
                "seeds": digests(seeds, SEEDS), "from": one_sum(start),
                "leans": one_sum(self.leans) if name in ("b2", "s2") else ""}

    def texts(self):
        """All files among the sources of the three libraries, by their names below that folder."""
        return [pathlib.Path(f"{top}.lean") for top in LIBRARIES if (self.sources / f"{top}.lean").is_file()] \
            + files_below(self.sources, LIBRARIES)

    def written(self, name):
        """What the step left on the disk, by its sums."""
        folder = self.out / name
        if name[0] == "c":
            return digests(self.out, ["c2.txt"]) if (self.out / "c2.txt").exists() else {}
        if not folder.is_dir():
            return {}
        return digests(folder, module_files(folder) if name[0] == "b" else [file for file in SEEDS if (folder / file).exists()])

    def run(self, name):
        words, seeds, shows = self.step(name)
        folder = self.out / name
        if name[0] == "s" and folder.exists():
            folder.rename(self.out / f"{name}.old-{time.strftime('%Y%m%dT%H%M%S')}")   # `seeds` makes a new folder
        # `build` goes on in its own folder; `seeds` makes its own beside others, so it gets a folder of that name to make it in.
        if name[0] == "b":
            folder.mkdir(exist_ok=True)
        place = self.out / "making" / name
        if name[0] == "s":
            place.mkdir(parents=True, exist_ok=True)
            words[words.index("--out") + 1] = str(place / name)
            shutil.rmtree(place / name, ignore_errors=True)
        environment = {"PATH": "/usr/bin:/bin", "HOME": str(self.out / "home"), "LANG": "C.UTF-8", "GFORTH": str(self.gforth),
                       "LEANFORTH_SEEDS": str(self.known if name[1] == "3" else seeds), "XDG_CACHE_HOME": str(self.out / "cache")}
        shown = [seeds, *shows, *([self.known] if name[1] == "3" else [])]
        start = time.monotonic()
        with open(self.out / f"{name}.txt", "w") as said:
            run = subprocess.Popen([*self.shut_in([folder] if name[0] == "b" else [place] if name[0] == "s" else [], shown),
                                    str(self.options.leanforth), *words], env=environment, cwd=self.out / "home",
                                   stdin=subprocess.DEVNULL, stdout=said, stderr=subprocess.STDOUT)
            _, ended, used = os.wait4(run.pid, 0)   # (its own processes with it, and no other step's)
        status = run.returncode = os.waitstatus_to_exitcode(ended)
        if name[0] == "s" and status == 0:
            (place / name).rename(folder)
        return {"status": status, "seconds": round(time.monotonic() - start),
                "cpuSeconds": round(used.ru_utime + used.ru_stime), "largestProcessMB": used.ru_maxrss // 1024}

    # ---- What must come out: a list of what did not.
    def shipped(self):
        """The sums of Lean's own module files, taken once."""
        file, begun = self.out / "shipped.json", self.out / "shipped.json.begun"
        if not file.exists():
            begun.write_text(json.dumps(digests(self.shipped_in, module_files(self.shipped_in)), indent=0))
            begun.replace(file)
        return json.loads(file.read_text())

    @staticmethod
    def differing(ours, wanted):
        return sorted(name for name in {*ours, *wanted} if ours.get(name) != wanted.get(name))

    def told(self, name):
        """The last line of JSON that a step said; {} for none."""
        lines = [line for line in (self.out / f"{name}.txt").read_text().splitlines() if line.startswith("{")]
        try:
            return json.loads(lines[-1]) if lines else {}
        except ValueError:
            return {}

    def seeds_told(self, name):
        """The sums cannot tell our files from Lean's, which are the same: the report of `seeds` must say whose they were."""
        told, all_of = self.told(name), len([file for file in self.written(f"b{name[1]}") if file.endswith(".olean")])
        wanted = {"modules": all_of, "builtHere": all_of, "asStage0": all_of if name == "s1" else 0,
                  "withOwnSeeds": all_of if name == "s3" else 0}
        return [f"{word}: {told.get(word)}, not {count}" for word, count in wanted.items() if told.get(word) != count]

    def wrong(self, name, sums):
        """What is not as wanted: what the step said of itself first, then the files."""
        said = self.seeds_told(name) if name[0] == "s" else []
        if name[0] == "b" and (self.told(name).get("format") != "leanforth-build" or "noRecords" in self.told(name)):
            said = ["no records of its modules, or no whole report"]
        return said + self.wrong_files(name, sums)

    def wrong_files(self, name, sums):
        if name == "b1":
            return self.differing(sums, self.shipped())
        if name == "b2":
            return self.differing(sums, self.written("b1") | self.leans)
        if name == "s1":
            return self.differing(sums, digests(self.known, SEEDS))
        if name == "c2":
            return self.check_told()
        if name == "s2":
            told = seeds_compared(self.out / "s1", self.out / "s2")
            self.modules = {module: what for file in told.values() for module, what in file.items()}
            return sorted({*self.modules} - {module_of(file) for file in self.leans})
        return self.differing(sums, self.written(name[0] + "2"))

    def check_told(self):
        said = (self.out / "c2.txt").read_text().splitlines()
        not_proved = [line for line in said if "NOT PROVED: " in line]
        whole = [line for line in said if "accepted in one session, 0 refused; 1 NOT PROVED" in line]
        refused = [line for line in said if line.startswith(("refused", "PARTIAL"))]
        return refused + [line for line in not_proved if not line.startswith("sorryAx; ")] + ([] if len(whole) == 1 else ["no whole session"])

    # ---- One step after the other.
    def fits(self, name):
        line = next((line for line in reversed(self.lines) if line["key"]["step"] == name), None)
        if line is None or line["status"] or line["key"] != self.key(name):
            return False
        sums = self.written(name)
        same = line["wrote"] == one_sum(sums) and line["said"] == self.said(name)
        return same and not self.wrong(name, sums)

    def said(self, name):
        file = self.out / f"{name}.txt"
        return digest(file) if file.exists() else ""

    def go(self):
        if not self.options.open and not shutil.which("bwrap"):
            print("NOT RUN: there is no bwrap here, which shuts a step in; --open runs the steps without it", file=sys.stderr)
            return 2
        if not self.options.open and (ROOT / ".tools").exists():
            print(f"NOT RUN: {ROOT} holds .tools, and so Lean's own files, which the steps must not see; use a checkout without it", file=sys.stderr)
            return 2
        if not self.options.open and (place := self.leans_files_in_reach()):
            print(f"NOT RUN: Lean's own files, {self.shipped_in}, would be in reach of the steps, which are shown {place}",
                  file=sys.stderr)
            return 2
        self.shipped()
        for name in STEPS:
            if self.fits(name):
                print(f"{name}: made before, as wanted", flush=True)
            elif not self.made(name):
                return 1
            if name == self.options.until:
                break
        return 0

    def made(self, name):
        key, self.modules = self.key(name), None
        line = {"key": key, **self.run(name)}
        sums = self.written(name)
        wrong = [f"status {line['status']}"] if line["status"] else self.wrong(name, sums)
        if key != self.key(name):
            wrong = ["what the step rests on changed while it ran"] + wrong
        line |= {"files": len(sums), "wrote": one_sum(sums), "said": self.said(name), "wrong": wrong, "asWanted": not wrong}
        if name == "b1":
            line["shipped"] = one_sum(self.shipped())   # the list that it was judged by, taken once
        if self.modules is not None:
            line["differs"] = self.modules
        self.lines.append(line)
        with open(self.log, "a") as log:
            log.write(json.dumps(line) + "\n")
        print(f"{name}: {'as wanted' if not wrong else 'NOT AS WANTED: ' + ', '.join(map(str, wrong[:20]))}; {len(sums)} files, "
              f"{line['seconds']} s, {line['cpuSeconds']} s of processors, largest process {line['largestProcessMB']} MB", flush=True)
        return not wrong


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("out")
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parser.add_argument("--leans")
    parser.add_argument("--until", choices=STEPS, default=STEPS[-1])
    parser.add_argument("--jobs", type=int, default=2)
    for option in ("--max-seconds", "--max-memory", "--free"):
        parser.add_argument(option, type=int)
    parser.add_argument("--leanforth", default=ROOT / "bin" / "leanforth", help="another program (the tests' double)")
    parser.add_argument("--open", action="store_true", help="without bwrap; the lines say so")
    return Circle(parser.parse_args()).go()


if __name__ == "__main__":
    sys.exit(main())
