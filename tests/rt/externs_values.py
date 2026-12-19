#!/usr/bin/env python3
"""Pinned Lean's values for the externs of src/rt/externs.fs (slice S1 of the translation route).

Writes a Lean program of one #eval-like line per row, runs it with pinned Lean 4.35.0
(`lean --run`), and writes its output, tests/rt/externs-values.txt: one line per row, itself
Forth that tests/rt/externs.fs replays: a kind word (`w{` a word's 64-bit pattern, `i{` an
Int, `s{` a String's text to the end of the line), the Forth that computes it, `}=` and Lean's
result. Python and Lean only make the fixture; the replay is Forth.

Usage: python3 tests/rt/externs_values.py [--check] LEAN   (--check: compare, write nothing)
"""
import pathlib
import random
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent
rng = random.Random(20261219)

# (kind, Forth computing the value, Lean expression of the same value)
ROWS = []
EDGES = [0, 1, 2, 2**31, 2**32 - 1, 2**63 - 1, 2**63, 2**64 - 1]
for _ in range(12):
    h, k = rng.choice(EDGES + [rng.getrandbits(64)]), rng.getrandbits(64)
    ROWS.append(("w", f"{h} {k} uint64-mix-hash", f"(mixHash {h} {k}).toNat"))
for v in [0, 1, -1, -5, 2**62, 2**63 - 1, -2**63, -2**63 + 1]:
    ROWS.append(("i", f"{v % 2**64} int64-to-int-sint", f"(({v} : Int64).toInt)"))
for a in (0, 1):
    for b in (0, 1):
        lean = lambda x: "true" if x else "false"
        ROWS.append(("w", f"{a} {b} strict-or", f"(if strictOr {lean(a)} {lean(b)} then 1 else 0)"))
        ROWS.append(("w", f"{a} {b} strict-and", f"(if strictAnd {lean(a)} {lean(b)} then 1 else 0)"))
# ByteArray.beq (lean_sarray_dec_eq) on byte lists, and Array.propagateMark (the array
# it is given, whatever the mark).
def byte_array(xs):
    return "0 box mk-empty-byte-array" + "".join(f" {x} byte-array-push" for x in xs)


for xs, ys in [([], []), ([1, 2], [1, 2]), ([1, 2], [1, 3]), ([1, 2], [1]), ([255], [255]), ([0], [])]:
    ROWS.append(("w", f"{byte_array(xs)} {byte_array(ys)} sarray-dec-eq",
                 f"(if ByteArray.beq (ByteArray.mk #{xs}) (ByteArray.mk #{ys}) then 1 else 0)"))
ROWS.append(("w", "mk-empty-array 3 box array-push array-mark-linear mk-empty-array "
                  "4 box array-push 5 box array-push array-propagate-mark array-size",
             "(#[3].propagateMark #[4, 5]).size"))
FACTS = [("w", "version-get-major", "Lean.version.major"), ("w", "version-get-minor", "Lean.version.minor"),
         ("w", "version-get-patch", "Lean.version.patch"),
         ("w", "version-get-is-release", "(if Lean.version.isRelease then 1 else 0)"),
         ("s", "version-get-special-desc", "Lean.version.specialDesc"),
         ("w", "system-platform-nbits", "System.Platform.numBits"),
         ("w", "system-platform-windows", "(if System.Platform.isWindows then 1 else 0)"),
         ("w", "system-platform-osx", "(if System.Platform.isOSX then 1 else 0)"),
         ("w", "system-platform-linux", "(if System.Platform.getIsLinux () then 1 else 0)"),
         ("w", "system-platform-emscripten", "(if System.Platform.isEmscripten then 1 else 0)"),
         ("s", "system-platform-target", "System.Platform.target"),
         ("s", "get-githash", "Lean.githash"),
         ("w", "internal-is-stage0", "(if Lean.Internal.isStage0 () then 1 else 0)"),
         ("w", "internal-has-llvm-backend", "(if Lean.Internal.hasLLVMBackend () then 1 else 0)"),
         ("w", "get-max-ctor-fields", "Lean.getMaxCtorFields ()"),
         ("w", "get-max-ctor-scalars-size", "Lean.getMaxCtorScalarsSize ()"),
         ("w", "get-max-ctor-tag", "Lean.getMaxCtorTag ()"),
         ("w", "get-usize-size", "Lean.getUSizeSize ()")]
NAT_RESULTS = ("version-get-major", "version-get-minor", "version-get-patch", "system-platform-nbits",
               "get-max-ctor-fields", "get-max-ctor-scalars-size", "get-max-ctor-tag", "get-usize-size")
for kind, word, lean in FACTS:
    # a Nat result is a box (unboxed for the w kind); a String's text is read back
    forth = f"0 box {word}" + (" unbox" if word in NAT_RESULTS else "")
    ROWS.append((kind, forth, lean))


def program():
    # s! interpolates {..}: the kind word's brace is escaped
    body = "\n".join(f'  IO.println s!"{kind}\\{{ {forth} }}= {{{lean}}}"' for kind, forth, lean in ROWS)
    return "import Lean\n\ndef main : IO Unit := do\n" + body + "\n"


def main(argv):
    check = "--check" in argv
    args = [a for a in argv if a != "--check"]
    if len(args) != 1:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        src = pathlib.Path(tmp) / "ExternsValues.lean"
        src.write_text(program())
        out = subprocess.run([args[0], "-DwarningAsError=true", "--run", str(src)], capture_output=True,
                             text=True, timeout=600)
    if out.returncode != 0:
        print(out.stdout + out.stderr, file=sys.stderr)
        return 1
    target = ROOT / "externs-values.txt"
    if check:
        same = target.read_text() == out.stdout
        print(f"externs_values: {len(ROWS)} rows {'agree' if same else 'DIFFER'} with pinned Lean")
        return 0 if same else 1
    target.write_text(out.stdout)
    print(f"externs_values: {len(ROWS)} rows written to {target.relative_to(ROOT.parent.parent)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
