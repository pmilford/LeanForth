#!/usr/bin/env python3
"""bin/leanforth elab when a module file changes during the run (docs/adr/0038-mapped-module-files.md; make test-elab-mapped SEED=DIR).

  python3 tests/elab/elab_mapped.py --seeds DIR --lean LEAN --gforth GFORTH

No run maps a module file (switched off): each is read once into the run's own memory, and what happens to it on the disk after that
changes nothing. A.olean is made by pinned Lean with aNum = 5. A file that imports it writes over, replaces, cuts short or deletes it by
its own code, or another program does, also so that the system notes no new time of change (the blocks of two files exchanged, which any
user can do on ext4): the file's right theorem is accepted, and one that only the new bytes prove never is, however the file ends, with
--no-kept, --kept, --json, -o, --compare, --all and --final. With the mapping of ADR 0038 switched on the exchanged blocks were believed.
"""
import argparse, fcntl, os, pathlib, re, struct, subprocess, sys, tempfile, threading, time

from elab_corpus import ROOT, toolchain

A = "theorem a_one (a b : Nat) (h : a = b) : b = a := h.symm\n"
PROOF = "theorem b_one (a b : Nat) (h : a = b) : b = a := a_one a b h\n"
FIVE = "theorem five : aNum = 5 := rfl\n"
SEVEN = "theorem seven : aNum = 7 := rfl\n"
LIE = re.compile(r'^(seven|big): accepted|"declaration":"(seven|big)","verdict":"accepted"', re.M)
CHANGES = {
    "written again": 'let t ← IO.FS.readBinFile s; IO.FS.writeBinFile p t',
    "replaced": 'let t ← IO.FS.readBinFile s; IO.FS.writeBinFile (p ++ ".new") t; IO.FS.rename (p ++ ".new") p',
    "cut short": 'let t ← IO.FS.readBinFile p; IO.FS.writeBinFile p (t.extract 0 100)',
    "deleted": 'IO.FS.removeFile p',
}
ENDS = {
    "its own exit": "#eval (IO.Process.exit 0 : IO Unit)\n",
    "an error, then its own exit": "theorem d : 1 = 2 := rfl\n#eval (IO.Process.exit 0 : IO Unit)\n",
}
WAYS = (("--no-kept",), ("--no-kept", "--json"), ("--no-kept", "-o", "out.olean"), ("--no-kept", "--compare", "A.olean"), ("--kept",),
        ("--no-kept", "--json", "--all"), ("--final",))   # (a list tells its declarations in JSON alone)
MOVE_EXTENTS = 0xC028660F   # ext4's EXT4_IOC_MOVE_EXT


class Runs:
    def __init__(self, options, folder):
        self.folder, self.options, self.bad = folder, options, []
        self.olean, library = folder / "A.olean", toolchain(options.lean) / "lib" / "lean"
        self.environment = {**os.environ, "GFORTH": options.gforth, "LEANFORTH_KEPT": str(folder / "kept"), "LEAN_PATH": f"{library}:{folder}"}
        (folder / "list").write_text("change.lean\n")
        self.seven, self.five = self.compiled("7"), self.compiled("5")
        (folder / "seven").write_bytes(self.seven)

    def compiled(self, number):
        """A.olean as pinned Lean writes it, with this aNum."""
        (self.folder / "A.lean").write_text(f"def aNum : Nat := {number}\n" + A)
        self.olean.unlink(missing_ok=True)
        subprocess.run([self.options.lean, "-o", self.olean, "A.lean"], cwd=self.folder, env=self.environment, timeout=600, check=True)
        return self.olean.read_bytes()

    def put(self, data):
        """These bytes, page by page (so that their blocks can be exchanged), and old enough that a run could map them."""
        self.olean.unlink(missing_ok=True)
        with open(self.olean, "wb", buffering=0) as file:
            for at in range(0, len(data), 4096):
                file.write(data[at:at + 4096])
            os.fsync(file.fileno())
        time.sleep(4)

    def elab(self, way, code, rest):
        (self.folder / "change.lean").write_text(
            f'import A\n#eval show IO Unit from do\n  let p := "{self.olean}"\n  let s := "{self.folder}/seven"\n  {code}\n' + rest)
        run = subprocess.run([ROOT / "bin" / "leanforth", "elab", "--seeds", self.options.seeds, *way,
                              "list" if "--all" in way else "change.lean"],
                             text=True, cwd=self.folder, env=self.environment, timeout=1800, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return run.returncode, run.stdout

    def want(self, what, holds, said=""):
        print(f"{what}: {'as wanted' if holds else 'FAILED'}", flush=True)
        if not holds:
            print(said, flush=True)
            self.bad.append(what)

    def both(self, what, way, code):
        """The right theorems are accepted, status 0; with one that only the new bytes prove the status is another, and it is not."""
        self.put(self.five)
        status, said = self.elab(way, code, PROOF + FIVE)
        self.want(f"{what}, {' '.join(way)}: by what was read", status == 0 and ("b_one" in said and "accepted" in said), said)
        self.put(self.five)
        status, said = self.elab(way, code, PROOF + SEVEN)
        self.want(f"{what}, {' '.join(way)}: not by the new bytes", status not in (0, 6) and not LIE.search(said), said)


def exchanged(runs):
    """The blocks of A.olean exchanged for zeros by another program, while the file waits: number, size and times stay."""
    big = "0x" + 400000 * "f"
    data = runs.compiled(big)
    reached, done, donor = (runs.folder / name for name in ("reached", "done", "donor"))
    wait = f'IO.FS.writeFile "{reached}" ""\n  for _ in [0:600] do\n    unless (\u2190 System.FilePath.pathExists "{done}") do IO.sleep 100'
    tested, refused = [], []
    for way in WAYS[:2] + WAYS[4:]:
        runs.put(data)
        before, told, over = runs.olean.stat(), [], threading.Event()

        def exchange():
            while not reached.exists() and not over.wait(0.1):
                pass
            donor.write_bytes(b"x" * len(data))
            with open(donor, "r+b") as mine, open(runs.olean, "r+b") as theirs:
                for file in (mine, theirs):
                    os.fsync(file.fileno())
                os.posix_fadvise(theirs.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
                try:
                    fcntl.ioctl(mine, MOVE_EXTENTS, bytearray(struct.pack("=IIQQQQ", 0, theirs.fileno(), 20, 20, 10, 0)))
                except OSError as error:
                    told.append(str(error))
                os.posix_fadvise(theirs.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
            done.write_text("")

        other = threading.Thread(target=exchange)
        other.start()
        try:
            status, said = runs.elab(way, wait, "theorem big : (aNum >>> 800000) % 2 = 0 := rfl\n")
        finally:
            over.set()
            other.join()
            reached.unlink(missing_ok=True)
            done.unlink()
        now = runs.olean.stat()
        same = (before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) == (now.st_ino, now.st_size, now.st_mtime_ns, now.st_ctime_ns)
        if told or not same or runs.olean.read_bytes() == data:
            refused += told
            print(f"blocks exchanged, {' '.join(way)}: SKIPPED: "
                  + (told[0] if told else "the file's record changed" if not same else "the system kept the old bytes in its memory"), flush=True)
            continue
        tested.append(way)
        runs.want(f"blocks exchanged, {' '.join(way)}", status not in (0, 6) and not LIE.search(said), said)
    # (On another file system than ext4 there is no such call; there each way is refused.)
    runs.want("blocks were exchanged in one way at least, or the file system cannot", bool(tested) or len(refused) == 5)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    options.seeds = str(pathlib.Path(options.seeds).resolve())
    with tempfile.TemporaryDirectory() as name:
        runs = Runs(options, pathlib.Path(name))
        for way in WAYS:
            if "--compare" not in way:
                runs.both("written again", way, CHANGES["written again"])
        for what in ("replaced", "cut short", "deleted"):
            for way in (("--no-kept",), ("--kept",)):
                runs.both(what, way, CHANGES[what])
        for what, end in ENDS.items():
            for way in WAYS:
                runs.put(runs.five)
                status, said = runs.elab(way, CHANGES["written again"], SEVEN + end)
                runs.want(f"written again, {what}, {' '.join(way)}", status != 0 and not LIE.search(said), said)
        exchanged(runs)
    print(f"elab mapped: {len(runs.bad)} failures")
    return 1 if runs.bad else 0


if __name__ == "__main__":
    sys.exit(main())
