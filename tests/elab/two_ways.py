#!/usr/bin/env python3
"""Each step of the kernel's session in both ways, over whole runs of elab (ADR 0030; make test-two-ways SEED=DIR).

  python3 tests/elab/two_ways.py --seeds DIR --lean LEAN --gforth GFORTH [--lean-path DIR LIST]

Runs tests/bridge/two-ways-run.fs, which stages every step without text and as text and compares outcome, reason and
bytes. Without --lean-path: files of tests/elab/corpus.txt. With --lean-path: the files of LIST (one path a line), in the current folder, as
`elab --all` does; for Mathlib, in its folder. A fault in the walk that both ways share does not show here.
"""
import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
CORPUS = ("term", "definition", "kernel-rfl", "decide", "induction", "omega", "classical", "arithmetic")
MOST = 4 * 3600   # seconds


def corpus(names):
    parts = re.split(r"^=== (\S+)\n", (ROOT / "tests/elab/corpus.txt").read_text(), flags=re.M)
    texts = dict(zip(parts[1::2], parts[2::2]))
    marks = ("twin ", "status ", "says ", "never ", "lean ", "options ", "same-output", "import ")
    return {name: "".join(line for line in texts[name].splitlines(True) if not line.startswith(marks)) for name in names}


def run(options, folder, path, *arguments):
    """The exit status, the steps compared and the end of what was printed."""
    steps = pathlib.Path(folder) / "steps"
    steps.write_bytes(b"")
    environment = dict(os.environ, LF_TWO_WAYS=str(steps), LEANFORTH_LAUNCHER=str(ROOT / "bin/leanforth"),
                       LEAN_PATH=path)   # (as scripts/leanforth-run.sh hands it on)
    done = subprocess.run(
        [options.gforth, "-m", "3G", "-d", "64M", "-r", "128M", "-l", "64M", str(ROOT / "tests/bridge/two-ways-run.fs"),
         "-e", "elab-run (bye)", "--no-kept", "--seeds", options.seeds, *arguments],
        env=environment, capture_output=True, text=True, errors="replace", stdin=subprocess.DEVNULL, timeout=MOST)
    said = done.stdout + done.stderr
    return done.returncode - 100, steps.stat().st_size, "TWO WAYS DIFFER" in said, said[-600:]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(name, required=True)
    parser.add_argument("--lean-path", nargs=2, metavar=("DIR", "LIST"))
    options = parser.parse_args()
    options.seeds = str(pathlib.Path(options.seeds).resolve())
    library = subprocess.run([options.lean, "--print-prefix"], check=True, capture_output=True, text=True).stdout.strip() + "/lib/lean"
    wrong = 0
    with tempfile.TemporaryDirectory() as folder:
        if options.lean_path:
            path, names = options.lean_path
            runs = {names: (f"{path}:{library}", ["--all", names, "--jobs", "1"])}
        else:
            runs = {}
            for name, text in corpus(CORPUS).items():
                file = pathlib.Path(folder) / f"{name}.lean"
                file.write_text(text)
                runs[name] = (library, [str(file)])
        for name, (path, arguments) in runs.items():
            status, steps, differ, said = run(options, folder, path, *arguments)
            good = not differ and steps > 0 and (status == 0 or bool(options.lean_path))
            wrong += not good
            print(f"{'ok   ' if good else 'WRONG'} {name}: {steps} steps, status {status}" + ("" if good else "\n" + said))
    print("two ways:", "equal in every step" if not wrong else f"{wrong} runs are wrong")
    return bool(wrong)


if __name__ == "__main__":
    sys.exit(main())
