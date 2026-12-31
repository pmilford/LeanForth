#!/usr/bin/env python3
"""bin/leanforth elab when a module file is changed while it is mapped (docs/adr/0038-mapped-module-files.md; make test-elab-mapped SEED=DIR).

  python3 tests/elab/elab_mapped.py --seeds DIR --lean LEAN --gforth GFORTH

A.olean is made by pinned Lean. A file that imports it changes A.olean by its own code while it is checked: writes the same bytes
again, puts a copy in its place, cuts it short, deletes it; or another program, which has had A.olean mapped for writing and written to
it since before the run, spoils it: then it was read, not mapped, and the run goes by what it read. No other such run may accept anything or have status 0, write a module file or
keep a proof, with --no-kept, --kept and --all. --final, which reads the files into its own memory, accepts the first two; a file
that changes nothing is accepted in every way. The same for a file that ends early, in each way that it can, and for a module file that
is changed and put back with its times before the end.
"""
import argparse, mmap, os, pathlib, re, subprocess, sys, tempfile, threading, time

from elab_corpus import ROOT, toolchain

CHANGED = "a module file changed"
TELLS = re.compile(r'\w: accepted|"verdict":"accepted"|"proved":true|"accepted":[1-9]|accepted: [1-9]')
NOTHING = "nothing counts"
A = "theorem a_one (a b : Nat) (h : a = b) : b = a := h.symm\n"
PROOF = "theorem b_one (a b : Nat) (h : a = b) : b = a := a_one a b h\n"
CHANGES = {
    "written again": 'let t ← IO.FS.readBinFile p; IO.FS.writeBinFile p t',
    "replaced by a copy": 'let t ← IO.FS.readBinFile p; IO.FS.writeBinFile (p ++ ".new") t; IO.FS.rename (p ++ ".new") p',
    "cut short": 'let t ← IO.FS.readBinFile p; IO.FS.writeBinFile p (t.extract 0 100)',
    "deleted": 'IO.FS.removeFile p',
}
# How a file ends after that change: by itself with a proof that only the new bytes give, and in the ways in which a run stops early.
SEVEN = "theorem c : aNum = 7 := rfl\n"
ENDS = {
    "its end": "",
    "an error of Lean's": "theorem d : 1 = 2 := rfl\n",
    "its own exit": "#eval (IO.Process.exit 0 : IO Unit)\n",
    "an error, then its own exit": "theorem d : 1 = 2 := rfl\n#eval (IO.Process.exit 0 : IO Unit)\n",
    "no stack left": "unsafe def deep (n : Nat) : Nat := deep (n + 1) + 1\n#eval IO.println (unsafe deep 0)\n",
    "no end": "partial def loop (n : Nat) : IO Unit := loop (n + 1)\n#eval loop 0\n",
}
WAYS = (("--no-kept",), ("--no-kept", "--json"), ("--no-kept", "-o", "out.olean"), ("--no-kept", "--compare", "A.olean"), ("--kept",))


class Runs:
    def __init__(self, options, folder):
        self.folder, self.seeds, self.lean, self.bad = folder, options.seeds, options.lean, []
        self.olean = folder / "A.olean"
        library = toolchain(options.lean) / "lib" / "lean"
        self.environment = {**os.environ, "GFORTH": options.gforth, "LEANFORTH_KEPT": str(folder / "kept"),
                            "LEAN_PATH": f"{library}:{folder}"}
        (folder / "A.lean").write_text(A)
        (folder / "plain.lean").write_text("import A\n" + PROOF)
        (folder / "list").write_text("change.lean\n")

    def fresh(self, wait=True):
        """A.olean as Lean writes it, and old enough to be mapped."""
        self.olean.unlink(missing_ok=True)
        subprocess.run([self.lean, "-o", self.olean, "A.lean"], cwd=self.folder, env=self.environment, timeout=600, check=True)
        if wait:
            time.sleep(4)

    def change(self, code):
        text = f'import A\n#eval show IO Unit from do\n  let p := "{self.olean}"\n  {code}\n'
        (self.folder / "change.lean").write_text(text + PROOF)

    def elab(self, *arguments):
        run = subprocess.run([ROOT / "bin" / "leanforth", "elab", "--seeds", self.seeds, *arguments], text=True, cwd=self.folder,
                             env=self.environment, timeout=1800, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return run.returncode, run.stdout

    def number(self, value):
        """The bytes of a module file whose aNum is VALUE."""
        (self.folder / "A.lean").write_text(f"def aNum : Nat := {value}\n" + A)
        self.fresh(wait=False)
        return self.olean.read_bytes()

    def ends(self):
        """aNum is 5 when A is opened and 7 when c is checked, or 7 for a moment only; no way in which the file ends may tell c."""
        seven, five = self.folder / "seven", self.number(7)
        seven.write_bytes(five)
        five = self.folder / "five"
        five.write_bytes(self.number(5))
        write = f'IO.FS.writeBinFile p (\u2190 IO.FS.readBinFile "{seven}")'
        for what, end in ENDS.items():
            for way in WAYS:
                if what == "no end":
                    way = (*way, "--all") if "-o" not in way and "--compare" not in way else None
                if way is None:
                    continue
                self.olean.write_bytes(five.read_bytes())
                time.sleep(4)
                self.change(write)
                with open(self.folder / "change.lean", "a") as file:
                    file.write(SEVEN + end)
                limit = ("--max-seconds", "60", "list") if what == "no end" else ("change.lean",)
                status, said = self.elab(*way, *limit)
                told = NOTHING in said or what == "no end"   # (ended by the system: there is no report at all)
                self.want(f"seven for five, {what}, {' '.join(way)}", status not in (0, 1) and told and not TELLS.search(said)
                          and not (self.folder / "out.olean").exists(), said)

    def put_back(self):
        """Another file for a moment: the bytes and the times of before are back at the end, by another program, while c is checked."""
        for end in ("", ENDS["its own exit"]):
            for way in WAYS[:2] + WAYS[4:]:
                self.olean.write_bytes((self.folder / "five").read_bytes())
                time.sleep(4)
                reached, done = self.folder / "reached", self.folder / "done"
                wait = f'IO.FS.writeFile "{reached}" ""\n  for _ in [0:600] do\n    unless (\u2190 System.FilePath.pathExists "{done}") do IO.sleep 100'
                self.change(wait)
                with open(self.folder / "change.lean", "a") as file:
                    file.write(end)
                before, over = self.olean.stat(), threading.Event()

                def swap():
                    while not reached.exists() and not over.wait(0.1):
                        pass
                    for source in ("seven", "five"):
                        self.olean.write_bytes((self.folder / source).read_bytes())
                    os.utime(self.olean, ns=(before.st_atime_ns, before.st_mtime_ns))
                    done.write_text("")

                other = threading.Thread(target=swap)
                other.start()
                try:
                    status, said = self.elab(*way, "change.lean")
                finally:
                    over.set()
                    other.join()
                now = self.olean.stat()
                same = (now.st_size, now.st_mtime_ns, now.st_ino) == (before.st_size, before.st_mtime_ns, before.st_ino)
                self.want(f"put back with its times, {'exit' if end else 'its end'}, {' '.join(way)}", same and reached.exists() and
                          status not in (0, 1) and NOTHING in said and not TELLS.search(said), said)
                reached.unlink(missing_ok=True)
                done.unlink()

    def elab_beside_writer(self, *arguments):
        """The same, of a file whose code waits until this process, which has had A.olean mapped since before, wrote zeros over most of it."""
        self.fresh(wait=False)
        reached, done = self.folder / "reached", self.folder / "done"
        self.change(f'IO.FS.writeFile "{reached}" ""\n  for _ in [0:600] do\n'
                    f'    unless (\u2190 System.FilePath.pathExists "{done}") do IO.sleep 100')
        with open(self.olean, "r+b") as handle, mmap.mmap(handle.fileno(), 0) as memory:
            memory[100] = memory[100]
            time.sleep(4)

            def write():
                while not reached.exists() and not over.wait(0.1):
                    pass
                memory[100:] = bytes(len(memory) - 100)
                done.write_text("")

            over = threading.Event()
            writer = threading.Thread(target=write)
            writer.start()
            try:
                return self.elab(*arguments)
            finally:
                over.set()
                writer.join()
                reached.unlink(missing_ok=True)
                done.unlink()

    def want(self, what, holds, said=""):
        print(f"{what}: {'as wanted' if holds else 'FAILED'}", flush=True)
        if not holds:
            print(said, flush=True)
            self.bad.append(what)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    options.seeds = str(pathlib.Path(options.seeds).resolve())
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        runs = Runs(options, folder)
        runs.fresh()
        for way in ("--no-kept", "--final"):
            status, said = runs.elab(way, "plain.lean")
            runs.want(f"nothing changed, {way}", status == 0 and CHANGED not in said, said)
        status, said = runs.elab("--no-kept", "-o", "plain.olean", "plain.lean")
        runs.want("nothing changed, -o", status == 0 and (folder / "plain.olean").exists(), said)
        for what, code in CHANGES.items():
            runs.change(code)
            for way in (("--no-kept", "-o", "out.olean", "change.lean"), ("--kept", "change.lean"), ("--no-kept", "--all", "list")):
                runs.fresh()
                status, said = runs.elab(*way)
                told = CHANGED in said or what in ("cut short", "deleted")   # (what is gone can stop a run earlier)
                runs.want(f"{what}, {' '.join(way)}",
                          status not in (0, 1) and told and "b_one: accepted" not in said and not (folder / "out.olean").exists(), said)
        # A proof of A that the runs above looked at was kept by none of them.
        runs.fresh()
        status, said = runs.elab("--kept", "plain.lean")
        runs.want("nothing of those runs was kept", status == 0 and "kept proofs were believed" not in said, said)
        for way in ("--no-kept", "--kept", "--final"):
            status, said = runs.elab_beside_writer(way, "change.lean")
            runs.want(f"spoiled through a mapping from before, {way}", status == 0 and "b_one: accepted" in said and CHANGED not in said, said)
        runs.change(CHANGES["written again"])
        runs.fresh()
        status, said = runs.elab("--final", "change.lean")
        runs.want("written again, --final reads the file once", status == 0 and CHANGED not in said, said)
        # A file made just now is read, not mapped: a later change of it cannot hurt.
        runs.change(CHANGES["written again"])
        runs.fresh(wait=False)
        status, said = runs.elab("--no-kept", "change.lean")
        runs.want("a file made just now", status in (0, 2) and (status == 0 or CHANGED in said), said)
        runs.ends()
        runs.put_back()
    print(f"elab mapped: {len(runs.bad)} failures")
    return 1 if runs.bad else 0


if __name__ == "__main__":
    sys.exit(main())
