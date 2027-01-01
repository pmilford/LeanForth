"""A Gforth that could not be started is reported as such (review lib-tidy, note 9).

scripts/start-limit.sh's lf_start_report explains statuses 254 (bash could not fork: a
process limit) and 126/127 (an exec failed), with the user's threads and process limit, and
prints nothing for any other status. Then the real case: bin/leanforth runs a Gforth wrapper
that lowers its own process limit to 1 (`ulimit -u 1`, inherited only by that process, so
nothing else on the machine is touched) and execs scripts/gforth-strict.sh, whose first fork
is refused: the strict wrapper reports it, ends with 254, and bin/leanforth says "could not
start Gforth: resource limit", an internal fault (exit 5), instead of only "Gforth ended with
status 254". Bash retries a refused fork for about 15 seconds first.

Run from the repository root: python3 tests/scripts/test_start_limit.py
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
HELPER = ROOT / "scripts" / "start-limit.sh"
sys.path.insert(0, str(ROOT / "tests" / "support"))
from toolchain import gforth_options  # noqa: E402


def report(status):
    run = subprocess.run(["sh", "-c", f'. "{HELPER}"; lf_start_report who {status}; echo "rc $?"'],
                         capture_output=True, text=True, timeout=60)
    return run.stdout, run.stderr


class Report(unittest.TestCase):
    def test_refused_fork(self):
        out, err = report(254)
        self.assertEqual(out, "rc 0\n")
        self.assertRegex(err, r"^who: could not start Gforth: resource limit \(a process could not "
                              r"be started\); the user has [1-9][0-9]* threads, process limit \S+\n$")

    def test_failed_exec(self):
        for status in (126, 127):
            out, err = report(status)
            self.assertEqual(out, "rc 0\n")
            self.assertIn(f"who: could not start Gforth: exec failed (status {status})", err)

    def test_other_statuses_say_nothing(self):
        for status in (0, 1, 5, 100, 137, 255):
            self.assertEqual(report(status), ("rc 1\n", ""))

    def test_threads_counted_without_a_process(self):
        # The count includes at least this shell's own thread, and the limit is the shell's.
        run = subprocess.run(["bash", "-c", f'. "{HELPER}"; lf_user_threads; '
                                            'echo "$lf_threads $lf_nproc $(ulimit -u)"'],
                             capture_output=True, text=True, timeout=60)
        threads, limit, shell_limit = run.stdout.split()
        self.assertGreaterEqual(int(threads), 1)
        self.assertEqual(limit, shell_limit)


class Options(unittest.TestCase):
    """Gforth's start-up options (scripts/gforth-options, batch 9 item 6): lf_gforth_options
    reads the file's one line that is no comment, and both launchers, the strict wrapper (every
    Forth run of the Makefile) and bin/leanforth, start Gforth with them first."""
    def test_the_line_that_is_no_comment(self):
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "gforth-options").write_text("# -r 9\n\n-r 2M -d 3M\n",
                                                         encoding="utf-8")
            run = subprocess.run(["sh", "-c", f'. "{HELPER}"; lf_gforth_options "{folder}"; '
                                  'echo "[$lf_options]"'], capture_output=True, text=True,
                                 timeout=60)
        self.assertEqual(run.stdout, "[-r 2M -d 3M]\n")

    def test_shell_and_python_read_alike(self):
        # One rule for both readers (review b9 L3): each line stripped, # lines and empty ones
        # skipped, every other line kept in order, a last line without a newline counted.
        cases = {"  # c -d 1\n-r 1M\n-d 2M\n": ["-r", "1M", "-d", "2M"],
                 "-r 1M": ["-r", "1M"],
                 "# only\n\t-r 1M  \n\n  -d 2M": ["-r", "1M", "-d", "2M"],
                 "# none\n\n": []}
        for text, words in cases.items():
            with tempfile.TemporaryDirectory() as folder:
                (Path(folder) / "scripts").mkdir()
                (Path(folder) / "scripts" / "gforth-options").write_text(text, encoding="utf-8")
                run = subprocess.run(["sh", "-c", f'. "{HELPER}"; lf_gforth_options '
                                      f'"{folder}/scripts"; echo "$lf_options"'],
                                     capture_output=True, text=True, timeout=60)
                self.assertEqual((run.stdout.split(), gforth_options(Path(folder))),
                                 (words, words), repr(text))

    def test_crlf_lines(self):
        # A copy saved with CRLF ends (batch 10, item 6; .gitattributes keeps the checkout's
        # LF): both readers drop each line's carriage return, which never reaches Gforth.
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "scripts").mkdir()
            (Path(folder) / "scripts" / "gforth-options").write_bytes(
                b"# c\r\n\r\n  \r\n-r 1M\r\n-d 2M\r\n")
            run = subprocess.run(["sh", "-c", f'. "{HELPER}"; lf_gforth_options '
                                  f'"{folder}/scripts"; echo "[$lf_options]"'],
                                 capture_output=True, text=True, timeout=60)
            words = gforth_options(Path(folder))
        self.assertEqual((run.stdout, words), ("[-r 1M -d 2M]\n", ["-r", "1M", "-d", "2M"]))

    def test_both_launchers_pass_them_first(self):
        options = subprocess.run(["sh", "-c", f'. "{HELPER}"; lf_gforth_options "{ROOT}/scripts"; '
                                  'echo "$lf_options"'], capture_output=True, text=True,
                                 timeout=60).stdout.strip()
        self.assertRegex(options, r"^-r \S+")
        with tempfile.TemporaryDirectory() as folder:
            fake = Path(folder) / "gforth"
            fake.write_text('#!/bin/sh\necho "args: $*"\nexit 100\n', encoding="utf-8")
            fake.chmod(0o755)
            strict = subprocess.run([str(ROOT / "scripts/gforth-strict.sh"), "x.fs"],
                                    env={**os.environ, "LEANFORTH_GFORTH": str(fake)},
                                    capture_output=True, text=True, timeout=60)
            export, older, text = (subprocess.run(
                [str(ROOT / "bin/leanforth"), "check", *names], env={**os.environ, "GFORTH": str(fake)},
                capture_output=True, text=True, timeout=60).stdout
                for names in (["x.ndjson"], ["--old-text", "x.lf"], ["x.lf"]))
        self.assertEqual(strict.stdout, f"args: {options} x.fs\n")
        self.assertEqual(export, f"args: {options} {ROOT}/src/main.fs -e cli-main check x.ndjson\n")
        self.assertEqual(older, f"args: {options} {ROOT}/src/main.fs -e cli-main check --old-text x.lf\n")
        # A LeanForth text is elab's, with the larger stacks that Lean's code needs.
        self.assertRegex(text, rf"^args: (-[mdrl] \d+[GM] ){{4}}{ROOT}/src/load/elab\.fs "
                               r"-e caller-shut text-check-run \(bye\) x\.lf\n$")

    def test_every_option_with_a_value_may_stand_before_lean_path(self):
        """The launcher takes --lean-path itself, among the leading options: it must know which of
        elab's take a value. Those are read here from the words that take one."""
        source = "".join((ROOT / "src/cli" / name).read_text(encoding="utf-8") for name in ("elab.fs", "elab-all.fs"))
        taking = "|".join(map(re.escape, ["value-arg", *re.findall(r"^: (\S+) .*\bvalue-arg\b", source, re.M)]))
        named = rf'^  s" (--[a-z-]+)" option-is (?:dup )?if (?:.*(?<!\S)(?:{taking})(?!\S)|al al-\w+ true)'
        valued = sorted({*re.findall(named, source, re.M), "--seeds"})
        self.assertLessEqual({"--all", "--jobs", "--free", "--results", "--compare", "--packed", "--loaders"}, set(valued))
        with tempfile.TemporaryDirectory() as folder:
            fake = Path(folder) / "gforth"
            fake.write_text('#!/bin/sh\nshift 11\necho "$LEAN_PATH: $*"\nexit 100\n', encoding="utf-8")
            fake.chmod(0o755)
            for option in (*valued, "-D"):
                run = subprocess.run([str(ROOT / "bin/leanforth"), "elab", option, "7", "--lean-path", "/built", "--json", "f"],
                                     env={**os.environ, "GFORTH": str(fake), "LEAN_PATH": "/before"},
                                     capture_output=True, text=True, timeout=60)
                self.assertEqual((run.returncode, run.stdout), (0, f"/built:/before: {option} 7 --json f\n"), option)

    def test_a_command_that_never_asks_lean_path_refuses_it(self):
        """build and seeds take their imports from one folder: --lean-path is refused before Gforth starts."""
        for command in ("build", "seeds"):
            run = subprocess.run([str(ROOT / "bin/leanforth"), command, "--json", "--lean-path", "/built", "--out", "x"],
                                 env={**os.environ, "GFORTH": "/bin/false"}, capture_output=True, text=True, timeout=60)
            self.assertEqual((run.returncode, run.stdout, run.stderr), (4, "", f"leanforth {command}: it takes no --lean-path\n"))


class MakeSeeds(unittest.TestCase):
    def test_the_pinned_gforth_is_found(self):
        """scripts/make-seeds.sh without GFORTH: 1.0.2 of .tools, also beside 1.0.0 (made-up engines)."""
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            (root / "scripts").mkdir()
            for script in ("make-seeds.sh", "start-limit.sh"):
                shutil.copy(ROOT / "scripts" / script, root / "scripts")
            env = {k: v for k, v in os.environ.items() if k != "GFORTH"}
            for version in ("gforth", "gforth-1.0.2"):
                engine = root / ".tools" / version / "bin" / "gforth"
                engine.parent.mkdir(parents=True)
                engine.write_text(f"#!/bin/sh\necho {version}\n")
                engine.chmod(0o755)
            run = subprocess.run([root / "scripts" / "make-seeds.sh", "--index", root], env=env, text=True, capture_output=True)
            self.assertEqual((run.returncode, run.stdout, run.stderr), (0, "gforth-1.0.2\n", ""))

    def test_the_seeds_are_made_by_leanforth(self):
        """scripts/make-seeds.sh NEW-DIR runs bin/leanforth seeds on the module files beside LEAN; without seeds to run on it says what to do."""
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            for folder in ("scripts", "bin", "lean/bin"):
                (root / folder).mkdir(parents=True)
            shutil.copy(ROOT / "scripts" / "make-seeds.sh", root / "scripts")
            for program, text in (("bin/leanforth", 'printf "%s\\n" "$@"; exit 6'), ("lean/bin/lean", "echo Lean ran")):
                (root / program).write_text(f"#!/bin/sh\n{text}\n")
                (root / program).chmod(0o755)
            env = {**os.environ, "LEAN": str(root / "lean/bin/lean"), "LEANFORTH_SEEDS": "/seeds"}
            command = [root / "scripts" / "make-seeds.sh", "new dir"]
            run = subprocess.run(command, env=env, text=True, capture_output=True)
            self.assertEqual((run.returncode, run.stdout, run.stderr),
                             (6, f"seeds\n--from\n{root}/lean/bin/../lib/lean\n--out\nnew dir\n", ""))
            del env["LEANFORTH_SEEDS"]
            run = subprocess.run(command, env=env, text=True, capture_output=True)
            self.assertEqual((run.returncode, run.stdout), (2, ""))
            self.assertIn("--lean makes the first ones with Lean", run.stderr)


class RefusedFork(unittest.TestCase):
    def test_leanforth_says_gforth_could_not_start(self):
        with tempfile.TemporaryDirectory() as tmp:
            wrapper = Path(tmp) / "gforth-limited"
            wrapper.write_text("#!/bin/bash\nulimit -u 1\n"
                               f'exec "{ROOT}/scripts/gforth-strict.sh" "$@"\n')
            wrapper.chmod(0o755)
            env = dict(os.environ, GFORTH=str(wrapper))
            env.pop("LEANFORTH_STRICT_DEPTH", None)
            # The launchers share this report (scripts/leanforth-run.sh): bin/leanforth-checker's run
            # stands for bin/leanforth's and reads no front end.
            run = subprocess.run([str(ROOT / "bin" / "leanforth-checker"), "count", "--no-manifest",
                                  str(ROOT / "tests" / "reference" / "composition.ndjson")],
                                 capture_output=True, text=True, env=env, timeout=300,
                                 stdin=subprocess.DEVNULL)
        self.assertEqual(run.returncode, 5, run.stderr)
        self.assertIn("fork: Resource temporarily unavailable", run.stderr)
        self.assertRegex(run.stderr, r"gforth-strict: could not start Gforth: resource limit .*"
                                     r"the user has [1-9][0-9]* threads, process limit 1\n")
        self.assertRegex(run.stderr, r"leanforth: internal fault: could not start Gforth: resource "
                                     r"limit .*threads, process limit \S+\n")
        self.assertNotIn("Gforth ended with status", run.stderr)


if __name__ == "__main__":
    unittest.main()
