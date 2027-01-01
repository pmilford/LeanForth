#!/usr/bin/env python3
"""bin/leanforth-checker against bin/leanforth (make test-cli-checker; branch layered-loads).

bin/leanforth-checker runs the command line on the checker's load alone
(src/load/cli-checker.fs), and the export-only tests and pinned-Lean comparisons run it
(scripts/program_receipt.py's LEANFORTH, which its receipts name, the demos, the clamp's mutants, leanforth verify's
references), so that scripts/tested-tree.py reuses them across changes of the front end. This
test is what makes that sound: on every command below, exports and snapshots only, both
launchers give the same exit code, the same standard output and standard error and write the
same files, byte for byte; only the JSON report's "measured" part (wall and CPU time, peak
resident bytes) is left out, as it differs from run to run. It runs bin/leanforth, which loads
src/main.fs, so a change anywhere re-runs it, and a change of the front end that made the
whole load check an export otherwise than the checker's load fails here. A LeanForth text is
refused by bin/leanforth-checker (exit 4, said so) and checked by bin/leanforth.

GFORTH names the engine of both, as the Makefile passes it. Exit status 0 when all agree."""
import json
import os
import pathlib
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "tests" / "support"))
import one_word  # noqa: E402
import toolchain  # noqa: E402

FULL, CHECKER = ROOT / "bin" / "leanforth", ROOT / "bin" / "leanforth-checker"
TEST_LIMIT = int(os.environ.get("TEST_TIMEOUT", "1800"))
C = "tests/reference/composition.ndjson"
F = "tests/reference/constant-fixture.ndjson"
B = "tests/reference/inductive/blocks.ndjson"
AX = "tests/reference/inductive/axioms.ndjson"
W = "tests/core/check-declaration-cases/composition-wrong-argument.ndjson"
U = "tests/core/check-declaration-cases/composition-unsafe.ndjson"
DEP = "tests/cli/dependent.ndjson"
ODD = "tests/cli/odd-names.ndjson"
IND = "tests/cli/inductive.ndjson"
LF = "tests/author/01-identity.lf"
# OUT stands for a folder of the run's own.
COMMANDS = [
    [], ["help"], ["--help"], ["version"], ["capabilities"], ["nonsense"], ["check"],
    ["check", "no-such.ndjson"], ["check", C], ["check", F], ["check", B], ["check", AX],
    ["check", "--no-manifest", W], ["check", "--no-manifest", U], ["check", DEP], ["check", ODD], ["check", IND],
    ["check", "--json", C], ["check", "--json", "--no-manifest", W], ["check", "--strict-axioms", AX],
    ["check", "--jobs", "2", B], ["check", "--fuel", "10", C], ["check", "--memory-per-check", "1", B],
    ["check", "--fast", "--checked", C], ["check", "--record", "OUT/r.rec", C], ["check", "--save-snapshot",
                                                                            "OUT/s.lfsnap", B],
    ["print", C], ["print", "--detail", C], ["print", "--latex", C], ["print", "--lf", B],
    ["print", "--name", "nosuch", C], ["count", B], ["reexport", C, "OUT/copy.ndjson"], ["reexport", C, C],
    ["check", "--steps", "-", C], ["check", "--env", C, C], ["verify"], ["verify", "--help"],
    ["verify", "src/program/clamp.fs"],
]
# Commands that read what an earlier command of the same run wrote.
FOLLOW_ON = [(["check", "--record", "OUT/r.rec", C], ["replay", C, "OUT/r.rec"]),
             (["check", "--save-snapshot", "OUT/s.lfsnap", B], ["check", "--snapshot", "OUT/s.lfsnap", AX])]
# The JSON report's last member, "measured", to the report's closing brace: its times, peak
# resident bytes and, for a run with workers, the workers' times.
MEASURED = re.compile(r',"measured":\{"microseconds":.*\}(?=\}$)', re.M)


def run(tool, commands):
    """[(exit, stdout, stderr, {file: bytes})] of TOOL on each command list of COMMANDS (run in
    order, in one folder of their own, from the checkout)."""
    folder = tempfile.mkdtemp(prefix="lf-checker-launcher-")
    env = dict(os.environ, GFORTH=toolchain.gforth())
    found = []
    try:
        for argv in commands:
            done = subprocess.run([str(tool), *(a.replace("OUT", folder) for a in argv)], cwd=ROOT, env=env,
                                  capture_output=True, text=True, timeout=TEST_LIMIT, stdin=subprocess.DEVNULL)
            out, err = (MEASURED.sub(',"measured":?,', t).replace(folder, "OUT") for t in (done.stdout, done.stderr))
            files = {p.name: p.read_bytes() for p in sorted(pathlib.Path(folder).iterdir())}
            found.append((done.returncode, out, err, files))
    finally:
        shutil.rmtree(folder, ignore_errors=True)
    return found


class SameOutput(unittest.TestCase):
    def test_every_export_command_alike(self):
        for argv, full, checker in zip(COMMANDS, run(FULL, COMMANDS), run(CHECKER, COMMANDS)):
            with self.subTest(command=" ".join(argv)):
                self.assertEqual(full, checker)

    def test_commands_that_read_what_another_wrote(self):
        for pair in FOLLOW_ON:
            with self.subTest(command=" ".join(pair[1])):
                self.assertEqual(run(FULL, pair), run(CHECKER, pair))

    def test_the_comparison_sees_a_difference(self):
        full, checker = run(FULL, [["check", C]])[0], run(CHECKER, [["check", "--no-manifest", W]])[0]
        self.assertNotEqual(full, checker)


class Text(unittest.TestCase):
    def test_a_text_is_refused_by_the_checker_and_checked_by_leanforth(self):
        [(code, out, err, _)] = run(CHECKER, [["check", LF]])
        self.assertEqual(code, 4, out + err)
        self.assertEqual(out, "error: bin/leanforth-checker checks exports and snapshots only; check a LeanForth text with bin/leanforth\n")
        [(code, out, err, _)] = run(FULL, [["check", "--old-text", LF]])
        self.assertEqual(code, 0, out + err)
        self.assertIn("identity: accepted", out)

    def test_the_checker_runs_no_command_of_the_front_end(self):
        said = {"convert": "error: bin/leanforth-checker checks exports and snapshots only; parse a Lean file with bin/leanforth\n"}
        for command in ("elab", "convert", "run", "warm", "build", "seeds"):
            with self.subTest(command=command):
                [(code, out, err, _)] = run(CHECKER, [[command, LF]])
                expected = said.get(command, f"error: an unknown command: {command}\ntry: leanforth help\n")
                self.assertEqual((code, out), (4, expected), err)


NOTE = "note: the checker ran as machine code; to check all of it as Forth: --no-machine-code\n"
UNUSED = "note: machine code not used: it is for an export, on gforth-fast and x86-64\n"
AS_FORTH = "note: machine code not used: the checker runs as Forth\n"
LARGE = "tests/front/patterns-slice.ndjson"   # 3.6 MB
# On gforth-fast: the checker as machine code by --machine-code, or by itself for an export of 2 MB.
FAST = pathlib.Path(toolchain.gforth()).with_name("gforth-fast")


@unittest.skipUnless(FAST.exists() and platform.machine() == "x86_64", "machine code is for gforth-fast on x86-64")
class Checked(unittest.TestCase):
    """A copy of LeanForth whose word checker-translated? is TRANSLATED, so that both settings are tested whichever is the default."""
    translated = False

    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.TemporaryDirectory(prefix="lf-checker-way-")
        cls.addClassCleanup(cls.folder.cleanup)
        program = one_word.program_with(pathlib.Path(cls.folder.name) / "program", "src/cli/code-mode.fs", "checker-translated?", cls.translated)
        cls.tool = program / "bin" / "leanforth"

    def checked(self, *arguments, engine=FAST):
        with mock.patch.dict(os.environ, GFORTH=str(engine)):
            return run(self.tool, [["check", *arguments]])[0]

    def snapshot_says(self, note):
        """A check from a snapshot, alone or of an export over it, says how the checker ran, as one of an export does."""
        save = ["check", "--save-snapshot", "OUT/s.lfsnap", B]
        with mock.patch.dict(os.environ, GFORTH=str(FAST)):
            for more in ([], [AX]):
                with self.subTest(over=more):
                    asked, plain = (run(self.tool, [save, ["check", way, "--snapshot", "OUT/s.lfsnap", *more]])[1]
                                    for way in ("--machine-code", "--no-machine-code"))
                    self.assertIn(note, asked[1])
                    self.assertEqual((asked[0], asked[1].replace(note, ""), *asked[2:]), plain)
                    said = run(self.tool, [save, ["check", "--json", "--machine-code", "--snapshot", "OUT/s.lfsnap", *more]])[1]
                    self.assertNotIn("note:", said[1])


@unittest.skipUnless(FAST.exists() and platform.machine() == "x86_64", "machine code is for gforth-fast on x86-64")
class CheckerAsForth(Checked):
    """checker-translated? is false: the checker runs as Forth in every run of check, and one that asks otherwise is told so."""

    def test_never_machine_code(self):
        for argv in (["--no-manifest", LARGE], [C], ["--machine-code", C], ["--machine-code", "--no-manifest", W]):
            with self.subTest(command=" ".join(argv)):
                code, out, err, files = self.checked(*argv)
                self.assertEqual("--machine-code" in argv, AS_FORTH in out)
                self.assertNotIn("the checker ran as machine code", out + err)
                plain = self.checked("--no-machine-code", *(a for a in argv if a != "--machine-code"))
                self.assertEqual((code, out.replace(AS_FORTH, ""), err, files), plain)

    def test_a_snapshot_says_so(self):
        self.snapshot_says(AS_FORTH)


@unittest.skipUnless(FAST.exists() and platform.machine() == "x86_64", "machine code is for gforth-fast on x86-64")
class MachineCode(Checked):
    """checker-translated? is true, the checker as machine code (ADR 0034, slice 3): the same reports but for the note."""
    translated = True

    def test_same_reports(self):
        for argv in COMMANDS:
            if argv[:1] != ["check"] or not argv[1:] or {"--save-snapshot", "--record", "--env", "--checked"} & set(argv):
                continue
            with self.subTest(command=" ".join(argv)):
                plain = self.checked("--no-machine-code", *argv[1:])
                code, out, err, files = self.checked("--machine-code", *argv[1:])
                self.assertEqual({"--json", "--steps", "no-such.ndjson"} & set(argv) == set(), NOTE in out)
                self.assertEqual((code, out.replace(NOTE, ""), err.replace(NOTE, ""), files), plain)

    def test_a_snapshot_says_so(self):
        self.snapshot_says(NOTE)

    def test_json_says_so(self):
        with mock.patch.dict(os.environ, GFORTH=str(FAST)):
            for way, said in (("--machine-code", True), ("--no-machine-code", False)):
                done = subprocess.run([str(self.tool), "check", "--json", way, C], cwd=ROOT, capture_output=True, text=True,
                                      timeout=TEST_LIMIT, stdin=subprocess.DEVNULL)
                measured = json.loads(done.stdout)["measured"]
                self.assertEqual(measured.get("machineCode", False), said)
                self.assertEqual(measured.get("machineCodeWords", 0) > 7000, said)   # the checker's among them
                self.assertEqual(measured.get("machineCodeWordsNoRoom", 0), 0)

    def region_of(self, size):
        """W checked by the product as Forth, and by one with a region of SIZE bytes for its machine code (asm.fs)."""
        folder = tempfile.TemporaryDirectory(prefix="lf-region-")
        self.addCleanup(folder.cleanup)
        program = one_word.program_with(pathlib.Path(folder.name) / "program", "src/cli/code-mode.fs", "checker-translated?", True)
        asm = program / "src/lib/native/asm.fs"
        old, text = "268435456 unused 4 / umin", asm.read_text()
        self.assertEqual(text.count(old), 1)
        asm.write_text(text.replace(old, str(size)))
        with mock.patch.dict(os.environ, GFORTH=str(FAST)):
            return [run(program / "bin/leanforth", [["check", way, "--no-manifest", W]])[0]
                    for way in ("--no-machine-code", "--machine-code")]

    def test_no_addresses_for_the_region(self):
        """More than the system gives: the run goes on as Forth and says so."""
        plain, asked = self.region_of(2**60)
        note = "note: machine code not used: there was no room to make it\n"
        self.assertIn(note, asked[1])
        self.assertEqual((asked[0], asked[1].replace(note, ""), *asked[2:]), plain)

    def test_a_small_region(self):
        """Some words find no room, and the line says how many."""
        plain, asked = self.region_of(400000)
        note = re.search(r"note: the checker ran as machine code, but for \d+ words that found no room; to check .*\n", asked[1])
        self.assertIsNotNone(note, asked[1])
        self.assertEqual((asked[0], asked[1].replace(note[0], ""), *asked[2:]), plain)

    def test_what_others_rely_on(self):
        """A snapshot and a run record of a large export are made as Forth, and nobody has to ask for it."""
        for options, written in ((["--save-snapshot", "OUT/f"], ["f"]), (["--record", "OUT/f"], ["f"]), (["--checked"], [])):
            with self.subTest(options=options):
                code, out, err, files = self.checked(*options, LARGE)
                self.assertEqual(("machine code" in out + err, list(files)), (False, written), out[-300:] + err)
                self.assertEqual((code, out, err), self.checked("--no-machine-code", *options, LARGE)[:3])

    def test_large_export(self):
        """An export of 2 MB has machine code unasked, and a small one has not."""
        code, out, _, _ = self.checked("--no-manifest", LARGE)
        self.assertEqual((code, NOTE in out), (0, True), out[-300:])
        plain = self.checked("--no-manifest", "--no-machine-code", LARGE)
        self.assertEqual((0, out.replace(NOTE, "")), plain[:2])
        self.assertNotIn("machine code", self.checked(C)[1])

    def test_large_wrong_export(self):
        """Four workers at once, whose scheduling and publishing words machine code runs too, and many wrong proofs."""
        lines = (ROOT / LARGE).read_text().split("\n")
        theorems = [k for k, line in enumerate(lines) if line.startswith('{"thm":')]
        for before, k in zip(theorems[::5], theorems[1::5]):   # with the proof of the one before
            lines[k] = re.sub(r'"value":\d+', re.search(r'"value":\d+', lines[before])[0], lines[k])
        with tempfile.TemporaryDirectory() as folder:
            wrong = pathlib.Path(folder) / "wrong.ndjson"
            wrong.write_text("\n".join(lines))
            code, out, err, _ = self.checked("--no-manifest", "--jobs", "4", str(wrong))
            plain = self.checked("--no-manifest", "--jobs", "4", "--no-machine-code", str(wrong))
        self.assertEqual((code, out.count(NOTE), out.count(": rejected\n") > 400), (1, 1, True), out[-300:])
        self.assertEqual((code, out.replace(NOTE, ""), err), plain[:3])

    def test_not_used(self):
        """Another engine runs as Forth, and says so when machine code was asked for."""
        plain = toolchain.gforth()   # (from make: scripts/gforth-strict.sh)
        if pathlib.Path(plain).name.startswith("gforth-fast"):
            self.skipTest("GFORTH names the fast engine")
        self.assertIn(UNUSED, self.checked("--machine-code", C, engine=plain)[1])

    def test_refused(self):
        for arguments, said in ((["--machine-code", "--no-machine-code", C], "--machine-code and --no-machine-code together"),
                                (["--machine-code", "--save-snapshot", "OUT/s", C], "--save-snapshot runs without machine code"),
                                (["--machine-code", "--record", "OUT/r", C], "--record runs without machine code")):
            code, out, err, files = self.checked(*arguments)
            self.assertEqual((code, files), (4, {}))
            self.assertIn(said, out + err)


class BrokenCheckout(unittest.TestCase):
    """A checkout without scripts/leanforth-run.sh is an internal fault (exit 5), never a
    verdict (exit 1; review M1 of layered-loads)."""

    def test_a_missing_shared_script_is_an_internal_fault(self):
        folder = tempfile.mkdtemp(prefix="lf-broken-checkout-")
        try:
            shutil.copytree(ROOT / "bin", pathlib.Path(folder) / "bin")
            (pathlib.Path(folder) / "scripts").mkdir()
            shutil.copy(ROOT / "scripts" / "start-limit.sh", pathlib.Path(folder) / "scripts")
            for name in ("leanforth", "leanforth-checker"):
                done = subprocess.run(["bash", str(pathlib.Path(folder) / "bin" / name), "version"],
                                      cwd=folder, capture_output=True, text=True, timeout=TEST_LIMIT,
                                      stdin=subprocess.DEVNULL)
                self.assertEqual(done.returncode, 5, name + done.stdout + done.stderr)
                self.assertIn("leanforth: internal fault: cannot read scripts/leanforth-run.sh", done.stderr)
        finally:
            shutil.rmtree(folder, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
