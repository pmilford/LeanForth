#!/usr/bin/env python3
"""bin/leanforth check --olean on pinned Lean's module files (make test-olean; slice 6d).

check --olean MODULE --lean-path DIR reads MODULE's module files and their imports
(src/bridge/module-export.fs), writes their constants as lean4export's records and checks
them. Here, on Init.Prelude of pinned Lean's lib/lean (lean --print-prefix): every
declaration written accepted, the left-out count printed, the snapshot saved and read back
(with --any-lean-version: its records were written by LeanForth, githash "none") with the
module set as its store identity (each file read, its size and SHA-256), another for a
private part with a constant taken out; a term 20,000 deep and a string of 70,000
characters checked (modules made by tests/cli/olean-modules.lean); a theorem that uses an
unsafe axiom refused and the axiom named; the JSON report's counts with the lines of its own on standard error; a missing module and an
ill-formed name refused (exit 4) with the reason; every misuse of --olean and --lean-path
refused before anything is read.

GFORTH and LEAN name the engine and pinned Lean, as the Makefile passes them. Exit 0 when
all pass."""
import hashlib
import json
import os
import pathlib
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests" / "support"))
import toolchain  # noqa: E402

LEANFORTH = ROOT / "bin" / "leanforth"
TEST_LIMIT = int(os.environ.get("TEST_TIMEOUT", "1800"))
LIB = subprocess.run([toolchain.lean(), "--print-prefix"], capture_output=True, text=True,
                     check=True).stdout.strip() + "/lib/lean"
REBUILD = "; rebuild the module, and if this stays do not trust it"
PARTS = [f"Init/Prelude.olean{part}" for part in ("", ".server", ".private")]


def check(*args):
    env = dict(os.environ, GFORTH=toolchain.gforth())
    return subprocess.run([str(LEANFORTH), "check", *args], capture_output=True, text=True,
                          cwd=ROOT, env=env, timeout=TEST_LIMIT)


def identity(folder):
    """The store identity of Init.Prelude read from folder: its text's SHA-256 and size."""
    githash = subprocess.run([toolchain.lean(), "--githash"], capture_output=True,
                             text=True, check=True).stdout.strip()
    text = f"leanforth module files 2\ngithash {githash}\n"
    for part in PARTS:
        data = (pathlib.Path(folder) / part).read_bytes()
        text += f"file {part} {len(data)} {hashlib.sha256(data).hexdigest()}\n"
    return hashlib.sha256(text.encode()).hexdigest(), len(text)


class Parts:
    """The three parts of a module's files as one memory, to take a constant out:
    each part's base address is at its byte 80, its root's address at 88."""

    def __init__(self, folder):
        self.paths = [folder / part for part in PARTS]
        self.parts = [bytearray((folder / part).read_bytes()) for part in PARTS]

    def at(self, address):
        for data in self.parts:
            offset = address - struct.unpack_from("<Q", data, 80)[0]
            if 0 <= offset < len(data):
                return data, offset
        raise ValueError(hex(address))

    def cell(self, address, i):
        data, offset = self.at(address)
        return struct.unpack_from("<Q", data, offset + 8 * i)[0]

    def set_cell(self, address, i, value):
        data, offset = self.at(address)
        struct.pack_into("<Q", data, offset + 8 * i, value)

    def name(self, address):
        """A Name of strings, dotted ("" for the anonymous one)."""
        if address & 1:
            return ""
        text = self.cell(address, 2)
        if text & 1:
            return self.name(self.cell(address, 1)) + "." + str(text >> 1)
        data, offset = self.at(text)
        last = data[offset + 32:offset + 31 + self.cell(text, 1)].decode()
        return (self.name(self.cell(address, 1)) + "." + last).lstrip(".")

    def drop(self, name, parts=(0, 1, 2)):
        """The constant taken out of constNames and constants (the root's fields 1 and 2):
        the last entry in its place."""
        roots = [struct.unpack_from("<Q", self.parts[part], 88)[0] for part in parts]
        # (A set: two parts can share an array.)
        for names, constants in {(self.cell(root, 2), self.cell(root, 3)) for root in roots}:
            size = self.cell(names, 1)
            at = [self.name(self.cell(names, 3 + i)) for i in range(size)].index(name)
            for array in (names, constants):
                self.set_cell(array, 3 + at, self.cell(array, 2 + size))
                self.set_cell(array, 1, size - 1)
        for path, data in zip(self.paths, self.parts):
            path.write_bytes(data)


class Olean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory()
        cls.snapshot = str(pathlib.Path(cls.folder.name) / "prelude.lfsn")
        cls.run_ = check("--olean", "Init.Prelude", "--lean-path", LIB,
                         "--save-snapshot", cls.snapshot)

    @classmethod
    def tearDownClass(cls):
        cls.folder.cleanup()

    def test_prelude_checked(self):
        r = self.run_
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        lines = r.stdout.splitlines()
        self.assertEqual(lines[0], f"module files: 1 modules from {LIB}: 2340 constants, 2287 "
                         "written for the kernel, 0 theorems in two modules (the later "
                         "checked, the earlier's proof not)")
        self.assertIn("2287 declarations: 2287 accepted", r.stdout)
        self.assertEqual(lines[-1], "left out: 53 unsafe or partial constants, not checked: 32 "
                         "partial definitions, 11 unsafe definitions, 2 unsafe opaque "
                         "constants, 8 unsafe axioms, 0 unsafe of the other kinds")
        self.assertIn("snapshot: written to", r.stdout)

    def test_snapshot_read_back(self):
        r = check("--snapshot", self.snapshot, "--any-lean-version")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("2287 results taken from it", r.stdout)
        refused = check("--snapshot", self.snapshot)
        self.assertNotEqual(refused.returncode, 0)

    def saved_identity(self, snapshot):
        r = check("--snapshot", snapshot, "--any-lean-version", "--json")
        export = json.loads(r.stdout)["snapshot"]["export"]
        return export["sha256"], export["bytes"]

    def test_identity(self):
        """The snapshot's store identity names every file read."""
        self.assertEqual(self.saved_identity(self.snapshot), identity(LIB))

    def test_identity_of_a_changed_private_part(self):
        """A theorem taken out of every part; one out of .olean.private alone, where the constants
        come from, is refused, as the other parts still have it."""
        folder = pathlib.Path(self.folder.name) / "changed"
        (folder / "Init").mkdir(parents=True)
        for part in PARTS:
            shutil.copyfile(pathlib.Path(LIB) / part, folder / part)
        Parts(folder).drop("ULift.down_up")
        snapshot = str(folder / "changed.lfsn")
        r = check("--olean", "Init.Prelude", "--lean-path", str(folder), "--save-snapshot",
                  snapshot)
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr)
        self.assertIn(": 2339 constants, ", r.stdout.splitlines()[0])
        self.assertEqual(self.saved_identity(snapshot), identity(folder))
        self.assertNotEqual(identity(folder), identity(LIB))
        Parts(folder).drop("Eq.symm", parts=(2,))
        r = check("--olean", "Init.Prelude", "--lean-path", str(folder))
        self.assertEqual((r.returncode, r.stdout), (4, "error: module files: the private part of its "
                         f"module Init.Prelude lacks Eq.symm{REBUILD}\n"))

    def made(self):
        """The folder of the modules that olean-modules.lean makes, once."""
        folder = pathlib.Path(self.folder.name) / "made"
        if not folder.is_dir():
            folder.mkdir()
            subprocess.run([toolchain.lean(), "--run", "tests/cli/olean-modules.lean", str(folder)],
                           check=True, cwd=ROOT, timeout=TEST_LIMIT)
        return folder

    def test_made_modules(self):
        """A deep term and a long record checked; an unsafe axiom a safe theorem uses named; the
        axioms of a theorem over a type whose recursor alone is refused, all of them named."""
        folder = f"{self.made()}:{LIB}"
        r = check("--olean", "Large", "--lean-path", folder)
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr)
        self.assertIn("\ndeep: accepted", r.stdout)
        self.assertIn("\nlong: accepted", r.stdout)
        r = check("--olean", "UsesUnsafe", "--lean-path", folder)
        self.assertEqual((r.returncode, r.stdout), (4, "error: module files: the constant "
                         "'trick' is unsafe or partial, and a safe constant uses it\n"))
        r = check("--olean", "ThroughB3", "--lean-path", str(folder))
        self.assertEqual(r.returncode, 1, r.stdout[-2000:] + r.stderr)
        self.assertIn("\nT.rec: rejected\n", r.stdout)
        self.assertIn("\nviaT: accepted; axioms: unlisted; NOT PROVED: depends on A\n", r.stdout)
        self.assertIn("\nviaTandB: accepted; axioms: unlisted; NOT PROVED: depends on A, B, b\n",
                      r.stdout)

        self.parts_agree(folder)

    def parts_agree(self, folder):
        """ADR 0024 R9: what the public and the server part say is what is checked."""
        r = check("--olean", "Honest", "--lean-path", str(folder))
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr)
        self.assertIn("\nclaim_holds: accepted", r.stdout)
        for module, said in (
                ("PublicOther", f"the exported and the private part of 'Claim' (module PublicOther) differ{REBUILD}"),
                ("ServerOther", f"the exported and the private part of 'Claim' (module ServerOther) differ{REBUILD}"),
                ("PublicMore", f"the private part of its module PublicMore lacks other{REBUILD}"),
                ("PublicSafe", f"the exported and the private part of 'bad' (module PublicSafe) differ{REBUILD}"),
                ("OtherImports", f"the parts of the module OtherImports import different modules{REBUILD}")):
            r = check("--olean", module, "--lean-path", str(folder))
            self.assertEqual((r.returncode, r.stdout), (4, f"error: module files: {said}\n"), module)
            r = self.session(module, folder)
            self.assertEqual(r.returncode, 4, module)
            self.assertIn(f"error: module files: {said}\n", r.stdout, module)

    def session(self, module, folder, *more):
        return check("--olean", module, "--lean-path", str(folder), "--session", *more)

    def test_session(self):
        """The same constants in one session: a row of the table, the same number accepted."""
        r = self.session("Init.Prelude", LIB)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        lines = r.stdout.splitlines()
        self.assertEqual(lines[1].split()[:2], ["2287", "1997"])
        self.assertEqual(len(lines[1].split()), 6)
        self.assertEqual(lines[-3:], [
            "sorryAx; NOT PROVED: depends on sorryAx",
            "2287 constants of 1 modules accepted in one session, 0 refused; 1 NOT PROVED (an axiom "
            "outside the allowlist); 0 theorems in two modules, 0 with another proof there: 0 accepted, 0 refused",
            "left out: 53 unsafe or partial constants, not checked: 32 partial definitions, 11 unsafe "
            "definitions, 2 unsafe opaque constants, 8 unsafe axioms, 0 unsafe of the other kinds"])
        self.assertEqual(self.session("Init.Prelude", LIB, "--strict-axioms").returncode, 6)
        r = self.session("Init.Prelude", LIB, "--constants", "100")
        lines = r.stdout.splitlines()
        accepted = int(lines[-3].split()[0])
        self.assertEqual(r.returncode, 0)
        self.assertTrue(100 <= accepted < 200, accepted)
        self.assertEqual(lines[-1], "PARTIAL: stopped at --constants 100; not checked: "
                         f"{2287 - accepted} constants of the modules read")

    def test_a_constant_no_block_has(self):
        """A constructor and recursors that their types' blocks do not have: refused as without
        --session, status 4 both ways."""
        fixtures = ROOT / "tests/bridge/fixtures"
        r = check("--olean", "SmallStray", "--lean-path", str(fixtures))
        self.assertEqual((r.returncode, r.stdout), (4, "error: module files: the constant "
                         "'strayCtor' was not written\n"))
        r = self.session("SmallStray", fixtures)
        self.assertEqual(r.returncode, 4, r.stdout + r.stderr)
        self.assertEqual([line.split(": ")[1] for line in r.stdout.splitlines()
                          if line.startswith("refused: ")],
                         ["useStray", "strayCtor", "strayRec", "noBlock", "noType", "lost"])
        self.assertIn("\n5 constants of 1 modules accepted in one session, 6 refused; ", r.stdout)

    def test_session_of_made_modules(self):
        """A constant refused and the run going on; two theorems of one name are one; two
        other constants of one name end the run, as do a missing module and an unsafe use."""
        path = f"{self.made()}:{LIB}"
        r = self.session("Both", path)
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        refused = [line for line in r.stdout.splitlines() if line.startswith("refused: ")]
        self.assertEqual([line.split(": ")[1] for line in refused], ["bad", "overBad"])
        self.assertTrue(refused[0].startswith("refused: bad: rejected ("), refused)
        self.assertIn("(it rests on bad)", refused[1])
        self.assertIn("2290 constants of 3 modules accepted in one session, 2 refused; ", r.stdout)
        self.assertIn("; 1 theorems in two modules", r.stdout)
        r = self.session("Clash", path)
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("error: module files: two constants named 'n', in Two and Clash\n", r.stdout)
        r = self.session("UsesUnsafe", path)
        self.assertEqual(r.returncode, 4, r.stdout + r.stderr)
        self.assertIn("refused: user: the constant 'trick' is unsafe or partial", r.stdout)
        for made in sorted(self.made().glob("Small*.olean")):   # tests/cli/library.fs reads these
            kept = ROOT / "tests/bridge/fixtures" / made.name
            self.assertEqual(made.read_bytes(), kept.read_bytes(), made.name)
        r = self.session("No.Such", path)
        self.assertEqual(r.returncode, 4)
        self.assertIn(f"object file '{self.made()}/No/Such.olean' of module No.Such does not exist",
                      r.stdout)

    def test_json(self):
        r = check("--olean", "Init.Prelude", "--lean-path", LIB, "--json")
        self.assertEqual(r.returncode, 0, r.stderr)
        report = json.loads(r.stdout)
        self.assertEqual(report["counts"]["accepted"], 2287)
        self.assertEqual(report["counts"]["declarations"], 2287)
        self.assertIn("module files: 1 modules", r.stderr)
        self.assertIn("left out: 53 unsafe or partial constants", r.stderr)

    def test_refused(self):
        r = check("--olean", "No.Such", "--lean-path", LIB)
        self.assertEqual(r.returncode, 4)
        self.assertEqual(r.stderr + r.stdout, f"error: module files: object file '{LIB}/No/"
                         "Such.olean' of module No.Such does not exist\n")
        r = check("--olean", "A..B", "--lean-path", LIB)
        self.assertEqual((r.returncode, r.stdout), (4, "error: module files: ill-formed import\n"))

    def test_misuse(self):
        for args, said in ((["--lean-path", LIB], "--lean-path goes with --olean"),
                           (["--olean", "Init.Prelude"], "--olean needs --lean-path DIR"),
                           (["--olean", "Init.Prelude", "--lean-path", LIB,
                             "tests/cli/chain.ndjson"],
                            "--olean reads module files: no EXPORT, --snapshot or --record"),
                           (["--session", "x"], "--session goes with --olean"),
                           (["--olean", "A", "--lean-path", "x", "--constants", "5"],
                            "--constants goes with --session"),
                           (["--olean", "A", "--lean-path", "x", "--session", "--json"],
                            "--session goes without --json, --save-snapshot, --jobs, --resources and --fuel"),
                           (["--olean", "A", "--lean-path", "x", "--session", "--constants", "0"],
                            "not a number of constants")):
            r = check(*args)
            self.assertEqual(r.returncode, 4, args)
            self.assertIn("error: " + said, r.stdout + r.stderr, args)


if __name__ == "__main__":
    unittest.main()
