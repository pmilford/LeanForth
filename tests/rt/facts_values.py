#!/usr/bin/env python3
"""Pinned Lean's values for the build's facts of src/rt/facts.fs (part P3a of the translation route).

Writes a Lean module of one line per row, runs it with pinned Lean 4.35.0 (`lean --run`), and
writes its output, tests/rt/facts-values.txt: one line per row, itself Forth that tests/rt/facts.fs
replays (the form of tests/rt/externs_values.py: a kind word, `w{` a word's 64-bit pattern or `s{` a
String's text to the end of the line, the Forth that computes it, `}=` and Lean's result). The facts
of Lean.Shell and Lean.Compiler.FFI are private to their modules, so the program is a module that
imports them with `import all`. The hardware concurrency is the machine's, not the build's: it is
not a row (tests/rt/facts.fs compares it with lib/task.fs's count of the cores online).
Python and Lean only make the fixture; the replay is Forth.

Usage: python3 tests/rt/facts_values.py [--check] LEAN   (--check: compare, write nothing)
"""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent


def flag(lean):
    return f"(if {lean} then 1 else 0)"


# (kind, Forth computing the value, Lean expression of the same value); every word takes Unit.
NATS = [("closure-max-args", "Lean.closureMaxArgsFn ()"), ("max-small-nat", "Lean.maxSmallNatFn ()"),
        ("libuv-version", "Lean.libUVVersionFn ()"), ("openssl-version", "Lean.openSSLVersionFn ()"),
        ("internal-get-default-max-heartbeat", "Lean.Internal.getDefaultMaxHeartbeat ()"),
        ("internal-get-default-max-memory", "Lean.Internal.getDefaultMaxMemory ()")]
RAWS = [("internal-get-believer-trust-level", "Lean.Internal.getBelieverTrustLevel ()"),
        ("internal-is-debug", flag("Lean.Internal.isDebug ()")),
        ("internal-is-multi-thread", flag("Lean.Internal.isMultiThread ()")),
        ("internal-has-address-sanitizer", flag("Lean.Internal.hasAddressSanitizer ()")),
        ("internal-get-default-verbose", flag("Lean.Internal.getDefaultVerbose ()"))]
TEXTS = [("0 box internal-get-build-type", "Lean.Internal.getBuildType ()"),
         ("0 box get-leanc-extra-flags", "Lean.Compiler.FFI.getLeancExtraFlags ()"),
         ("0 box get-leanc-internal-flags", "Lean.Compiler.FFI.getLeancInternalFlags ()"),
         ("0 box get-internal-linker-flags", "Lean.Compiler.FFI.getBuiltinInternalLinkerFlags ()"),
         ("1 get-linker-flags", "Lean.Compiler.FFI.getBuiltinLinkerFlags true"),
         ("0 get-linker-flags", "Lean.Compiler.FFI.getBuiltinLinkerFlags false")]
ROWS = ([("w", f"0 box {word} unbox", lean) for word, lean in NATS]
        + [("w", f"0 box {word}", lean) for word, lean in RAWS]
        + [("s", forth, lean) for forth, lean in TEXTS])


def program():
    # s! interpolates {..}: the kind word's brace is escaped
    body = "\n".join(f'  IO.println s!"{kind}\\{{ {forth} }}= {{{lean}}}"' for kind, forth, lean in ROWS)
    return ("module\n\nimport Lean\nimport all Lean.Shell\nimport all Lean.Compiler.FFI\n\n"
            "public def main : IO Unit := do\n" + body + "\n")


def main(argv):
    check = "--check" in argv
    args = [a for a in argv if a != "--check"]
    if len(args) != 1:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / "FactsValues.lean"
        src.write_text(program())
        out = subprocess.run([args[0], "-DwarningAsError=true", "--run", str(src)], capture_output=True,
                             text=True, timeout=600)
    if out.returncode != 0:
        print(out.stdout + out.stderr, file=sys.stderr)
        return 1
    target = ROOT / "facts-values.txt"
    if check:
        same = target.read_text() == out.stdout
        print(f"facts_values: {len(ROWS)} rows {'agree' if same else 'DIFFER'} with pinned Lean")
        return 0 if same else 1
    target.write_text(out.stdout)
    print(f"facts_values: {len(ROWS)} rows written to {target.relative_to(ROOT.parent.parent)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
