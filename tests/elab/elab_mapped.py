#!/usr/bin/env python3
"""bin/leanforth elab when a module file is changed while it is mapped (docs/adr/0038-mapped-module-files.md; make test-elab-mapped SEED=DIR).

  python3 tests/elab/elab_mapped.py --seeds DIR --lean LEAN --gforth GFORTH

A.olean is made by pinned Lean. A file that imports it changes A.olean by its own code while it is checked: writes the same bytes
again, puts a copy in its place, cuts it short, deletes it; or another program, which has had A.olean mapped for writing and written to
it since before the run, writes to it once more. No such run may accept anything or have status 0, write a module file or
keep a proof, with --no-kept, --kept and --all. --final, which reads the files into its own memory, accepts the first two; a file
that changes nothing is accepted in every way.
"""
import argparse, mmap, os, pathlib, subprocess, sys, tempfile, threading, time

from elab_corpus import ROOT, toolchain

CHANGED = "a module file changed"
A = "theorem a_one (a b : Nat) (h : a = b) : b = a := h.symm\n"
PROOF = "theorem b_one (a b : Nat) (h : a = b) : b = a := a_one a b h\n"
CHANGES = {
    "written again": 'let t ← IO.FS.readBinFile p; IO.FS.writeBinFile p t',
    "replaced by a copy": 'let t ← IO.FS.readBinFile p; IO.FS.writeBinFile (p ++ ".new") t; IO.FS.rename (p ++ ".new") p',
    "cut short": 'let t ← IO.FS.readBinFile p; IO.FS.writeBinFile p (t.extract 0 100)',
    "deleted": 'IO.FS.removeFile p',
}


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

    def elab_beside_writer(self, *arguments):
        """The same, of a file whose code waits until this process, which has had A.olean mapped since before, wrote to it again."""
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
                memory[100] = memory[100]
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
                          status not in (0, 1) and told and "accepted: b_one" not in said and not (folder / "out.olean").exists(), said)
        for way in ("--no-kept", "--kept"):
            status, said = runs.elab_beside_writer(way, "change.lean")
            runs.want(f"written to by a mapping from before, {way}", status == 2 and CHANGED in said and "accepted: b_one" not in said, said)
        status, said = runs.elab_beside_writer("--final", "change.lean")
        runs.want("written to by a mapping from before, --final", status == 0 and CHANGED not in said, said)
        runs.change(CHANGES["written again"])
        runs.fresh()
        status, said = runs.elab("--final", "change.lean")
        runs.want("written again, --final reads the file once", status == 0 and CHANGED not in said, said)
        # A proof of A that the runs above looked at was kept by none of them.
        runs.fresh()
        status, said = runs.elab("--kept", "plain.lean")
        runs.want("nothing of those runs was kept", status == 0 and "kept proofs were believed" not in said, said)
        # A file made just now is read, not mapped: a later change of it cannot hurt.
        runs.change(CHANGES["written again"])
        runs.fresh(wait=False)
        status, said = runs.elab("--no-kept", "change.lean")
        runs.want("a file made just now", status in (0, 2) and (status == 0 or CHANGED in said), said)
    print(f"elab mapped: {len(runs.bad)} failures")
    return 1 if runs.bad else 0


if __name__ == "__main__":
    sys.exit(main())
