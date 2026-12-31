#!/usr/bin/env python3
"""bin/leanforth elab --kept goes by the list of module files that an earlier run found good (docs/adr/0039-checked-module-files.md;
make test-elab-checked SEED=DIR).

  python3 tests/elab/elab_checked.py --seeds DIR --lean LEAN --gforth GFORTH

A second run says how many modules it did not look at; --no-kept, --final and `check` look at all. A library that changed is looked at,
also when only its .private part changed. A file's own code that reads a file over one not looked at ends without a verdict. And a
RECORDED LIMIT, that nobody forget it: with one false number in the list an ordinary run accepts a proof of False over an honest library;
--final must refuse it.
"""
import argparse, json, os, pathlib, re, struct, subprocess, sys, tempfile, time

from elab_corpus import ROOT, toolchain

BELIEVED = re.compile(r"development run: (\d+) of (\d+) modules were found good by an earlier run \(oldest: \d{4}-\d\d-\d\d\) and not looked at again")
GMP = 250 << 56


def number(limbs):
    return sum(limb << (64 * k) for k, limb in enumerate(limbs))


class Runs:
    def __init__(self, options, folder):
        self.folder, self.options, self.bad = folder, options, []
        self.library = toolchain(options.lean) / "lib" / "lean"
        self.kept = folder / "kept"
        self.environment = {**os.environ, "GFORTH": options.gforth, "LEANFORTH_KEPT": str(self.kept),
                            "LEAN_PATH": f"{self.library}:{folder}"}

    def put(self, name, text):
        (self.folder / name).write_text(text)

    def compile(self, module, text):
        """MODULE.olean as pinned Lean writes it. (It is mapped, and so asked about, only when it is some seconds old.)"""
        self.put(f"{module}.lean", text)
        for old in self.folder.glob(f"{module}.olean*"):
            old.unlink()
        subprocess.run([self.options.lean, "-o", f"{module}.olean", f"{module}.lean"], cwd=self.folder, env=self.environment,
                       timeout=600, check=True)

    def leanforth(self, *arguments, **more):
        run = subprocess.run([ROOT / "bin" / "leanforth", *arguments], text=True, cwd=self.folder, timeout=1800,
                             env={**self.environment, **more}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return run.returncode, run.stdout

    def elab(self, *arguments):
        return self.leanforth("elab", "--seeds", self.options.seeds, *arguments)

    def want(self, what, holds, said=""):
        print(f"{what}: {'as wanted' if holds else 'FAILED'}", flush=True)
        if not holds:
            print(said, flush=True)
            self.bad.append(what)


def not_looked_at(said):
    found = BELIEVED.search(said)
    return int(found[1]) if found else 0


def ordinary(runs):
    # (`module`: so that Lean writes three parts.)
    library = "module\npublic theorem a_one (a b : Nat) (h : a = b) : b = a := {}\n"
    runs.compile("A", library.format("h.symm"))
    runs.put("plain.lean", "import A\ntheorem b_one (a b : Nat) (h : a = b) : b = a := a_one a b h\n")
    time.sleep(4)
    status, said = runs.elab("--kept", "plain.lean")
    runs.want("the first run looks at all", status == 0 and not_looked_at(said) == 0 and "axioms: none" in said, said)
    # One module in a hundred is looked at all the same.
    status, said = runs.elab("--kept", "plain.lean")
    runs.want("the second goes by the list", status == 0 and not_looked_at(said) > 0, said)
    status, said = runs.elab("--kept", "--json", "plain.lean")
    report = next((json.loads(line) for line in said.splitlines() if line.startswith('{"format":"leanforth-elab-report"')), {})
    runs.want("--json says it", status == 0 and report.get("modulesBelieved", 0) > 0 and "modulesFrom" in report, said)
    # A list says it of all its files, as text and as JSON, and why no kept proof was used.
    runs.put("list", "plain.lean\n")
    status, said = runs.elab("--kept", "--all", "list")
    runs.want("a list says it", status == 0 and not_looked_at(said) > 0 and "elab --final --all LIST" in said, said)
    status, said = runs.elab("--kept", "--json", "--all", "list")
    last = next((json.loads(line) for line in said.splitlines() if line.startswith('{"format":"leanforth-elab-all"')), {})
    runs.want("a list's --json says it", status == 0 and last.get("modulesBelieved", 0) > 0 and "modulesFrom" in last, said)
    for way in ("--no-kept", "--final"):
        status, said = runs.elab(way, "plain.lean")
        runs.want(f"{way} looks at all", status == 0 and not_looked_at(said) == 0, said)
    # Another proof changes A.olean.private, and perhaps A.olean.server, not A.olean.
    before = (runs.folder / "A.olean").read_bytes()
    runs.compile("A", library.format("Eq.symm (Eq.trans h rfl)"))
    same = (runs.folder / "A.olean").read_bytes() == before
    time.sleep(4)
    status, said = runs.elab("--kept", "plain.lean")
    runs.want("only the private part of A changed", same and status == 0 and not_looked_at(said) > 0, said)
    # A file's own code that reads a file over A.olean, which was not looked at.
    runs.put("over.lean", f"""import Lean
import A
open Lean
unsafe def look : IO Unit := do
  let a ← (CompactedRegion.read "{runs.folder}/A.olean" #[] : IO (Unit × CompactedRegion))
  let _ ← (CompactedRegion.read "{runs.folder}/A.olean.server.copy" #[a.2] : IO (Unit × CompactedRegion))
  IO.println "read"
#eval look
theorem c_one : 1 = 1 := rfl
""")
    (runs.folder / "A.olean.server.copy").write_bytes((runs.folder / "A.olean.server").read_bytes())
    runs.elab("--kept", "over.lean")
    status, said = runs.elab("--kept", "over.lean")
    runs.want("its own code reads a file over one not looked at", status == 2 and "was not looked at in this run" in said, said)
    status, said = runs.elab("--no-kept", "over.lean")
    runs.want("--no-kept reads it", status == 0 and "read" in said.split(), said)


def forged(runs):
    """The reviewer's proof of False. N's own digits hold what looks like a small big number; M is N after that was changed to our layout."""
    def text(address):
        return (f"def n : Nat := {number([7, GMP, 1 | 1 << 32, address, 5])}\n"
                f"theorem differ : n ≠ {number([7, GMP, 1, 1, 5])} := by decide\n")

    olean = runs.folder / "Hon.olean"
    address = 1 << 46
    for _ in range(2):   # (the second time the address is the right one)
        runs.compile("Hon", text(address))
        data = olean.read_bytes()
        at = data.index(struct.pack("<QQQ", 7, GMP, 1 | 1 << 32)) + 8
        address = struct.unpack_from("<Q", data, 80)[0] + at + 24
    runs.put("Fine.lean", "import Hon\ntheorem fine : n ≠ n + 1 := fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_self n))\n#print axioms differ\n"
                          "theorem uses : ¬ (n = " + str(number([7, GMP, 1, 1, 5])) + ") := differ\n")
    runs.put("Boom.lean", "import Hon\ntheorem boom : False := differ rfl\n")
    time.sleep(4)
    status, said = runs.elab("--kept", "Fine.lean")
    runs.want("the honest library", status == 0, said)
    status, said = runs.elab("--kept", "Boom.lean")
    runs.want("no proof of False with the true list", status == 1 and "boom: accepted" not in said, said)
    forge = subprocess.run([runs.options.gforth, ROOT / "tests" / "elab" / "forge-parts.fs"], text=True, cwd=ROOT, timeout=300,
                           env={**runs.environment, "LF_KEPT": str(runs.kept), "LF_OLEAN": str(olean), "LF_NUMBER": str(at // 8)},
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    runs.want("the list is forged", forge.returncode == 0, forge.stdout)
    for way in (("--final",), ("--no-kept",)):
        status, said = runs.elab(*way, "Boom.lean")
        runs.want(f"{way[0]} refuses it with the forged list", status == 1 and "boom: accepted" not in said, said)
    # (In one run of a hundred the module is walked and the forged row found out.)
    status, said = runs.elab("--kept", "Boom.lean")
    if "was wrong about" in said:
        status, said = 0, "boom: accepted"
    runs.want("RECORDED LIMIT: an ordinary run accepts it", status == 0 and "boom: accepted" in said, said)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    options.seeds = str(pathlib.Path(options.seeds).resolve())
    with tempfile.TemporaryDirectory() as name:
        runs = Runs(options, pathlib.Path(name))
        ordinary(runs)
        forged(runs)
    print(f"elab checked: {len(runs.bad)} failures")
    return 1 if runs.bad else 0


if __name__ == "__main__":
    sys.exit(main())
