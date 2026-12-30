#!/usr/bin/env python3
"""A fault of the scheduler itself, below every CATCH, under bin/leanforth elab (make test-elab-modules).

  python3 tests/elab/elab_area_end.py --seeds DIR --lean LEAN --gforth GFORTH

Lean's tasks wait on stacks of their own (src/lib/area.fs). A THROW that nothing takes there ends
Gforth with status 1, which under elab means "refused as Lean refuses". The launcher must make
status 5 of it, and no declaration may be called accepted: the first task that the file starts is
made to end so, by a word planted between the loading of src/load/elab.fs and its run.

And the way a user starts elab: on the gforth-fast beside GFORTH, with the launcher's --ss-number=0
and without it (a processor that the launcher does not know), the same status and the same report,
but that the first ran as machine code and the second, where there is none, as Forth.
"""
import argparse, os, pathlib, shlex, subprocess, sys, tempfile

from elab_corpus import as_forth, toolchain

ROOT = pathlib.Path(__file__).resolve().parents[2]
PLANT = ("lf-rt order+ lf-rt-private order+ : dies ( -- ) -13 throw ; "
         ": planted ( t -- ) drop ['] dies 65536 dup dup dup area-new throw go-to ; "
         "' planted is run-task previous previous")
TEXT = "theorem a : 1 = 1 := rfl\ntheorem b : 2 + 2 = 4 := by decide +kernel\n"


def run(gforth, seeds, folder, plant):
    double = folder / "gforth"
    # The options of the entry's word come after it: the plant goes before the first -e.
    double.write_text(f"""#!/bin/bash
arguments=()
for a in "$@"; do
  if [ "$a" = -e ] && [ -z "$planted" ]; then planted=1; arguments+=(-e {shlex.quote(plant)}); fi
  arguments+=("$a")
done
exec {shlex.quote(gforth)} "${{arguments[@]}}"
""")
    double.chmod(0o755)
    (folder / "T.lean").write_text(TEXT)
    done = subprocess.run([ROOT / "bin/leanforth", "elab", "--no-kept", "--seeds", seeds, "T.lean"], cwd=folder, timeout=600,
                          capture_output=True, text=True, env=dict(os.environ, GFORTH=str(double)))
    return done.returncode, done.stdout, done.stderr


def started(gforth, seeds, folder, machine):
    """The file through the launcher on gforth-fast, as on MACHINE: status, output, errors. In a test run on machine
    code too on the engine itself: gforth-native.sh, its Gforth there, would translate the run as Forth."""
    own = dict(os.environ, GFORTH=str(gforth), HOSTTYPE=machine)
    if pathlib.Path(own.get("LEANFORTH_GFORTH", "")).name == "gforth-native.sh":
        own["LEANFORTH_GFORTH"] = own["LF_NATIVE_GFORTH"]
    done = subprocess.run([ROOT / "bin/leanforth", "elab", "--no-kept", "--seeds", seeds, "T.lean"], cwd=folder, timeout=600,
                          capture_output=True, text=True, env=own)
    return done.returncode, done.stdout, done.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    bad, os.environ["LEAN_PATH"] = [], str(toolchain(options.lean) / "lib/lean")
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        status, out, error = run(options.gforth, options.seeds, folder, "")
        if status != 0 or "b: accepted" not in out:
            bad.append(f"without the fault: status {status}\n{out}{error}")
        status, out, error = run(options.gforth, options.seeds, folder, PLANT)
        if status != 5 or "accepted" in out or "Undefined word" not in error:
            bad.append(f"with the fault: status {status}, not 5, or a verdict, or another end\n{out}{error}")
        fast = pathlib.Path(options.gforth).with_name("gforth-fast")
        if fast.exists():
            ways = [started(fast, options.seeds, folder, machine) for machine in ("x86_64", "another")]
            said = ["the checker ran as machine code;" in way[1] for way in ways]
            if (said != [True, False] or as_forth(ways[0][:2]) != ways[1][:2] or ways[0][2] != ways[1][2]
                    or ways[0][0] != 0 or "b: accepted" not in ways[0][1]):
                bad.append(f"gforth-fast with --ss-number=0 and without: {ways[0]}\n{ways[1]}")
        else:
            print(f"elab area end: no {fast}: --ss-number=0 not compared")
    print("\n".join(bad) or "elab area end: status 5 and no verdict; the same report with --ss-number=0")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
