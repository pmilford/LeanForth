#!/usr/bin/env python3
"""scripts/own-circle.py and scripts/seed_compare.py, with a small double of bin/leanforth in place of the builds."""
import importlib.util, json, pathlib, shutil, subprocess, sys, tempfile, unittest, unittest.mock

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import seed_compare  # noqa: E402
spec = importlib.util.spec_from_file_location("own_circle", ROOT / "scripts/own-circle.py")
oc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oc)

# The double: a module's part is its name, and "older" in Lean.App when it plays the older Lean. `faults` beside it: a line
# "STEP WHAT" for the build, the seeds or the check into or from that folder.
DOUBLE = '''#!/usr/bin/env python3
import json, pathlib, sys
words, here = sys.argv[1:], pathlib.Path(__file__).parent
faults = dict(line.split() for line in (here / "faults").read_text().splitlines())
def after(option): return pathlib.Path(words[words.index(option) + 1])
with open(here / "ran", "a") as ran: ran.write(" ".join(words[:1]) + "\\n")
if words[0] == "build":
    out = after("-o"); fault = faults.get(out.name)
    if fault == "fails": sys.exit(2)
    for module in ("Init", "Std", "Lean", "Lean/App", "Lean/B"):
        text = module + (" older" if module == "Lean/App" and "--as-stage0" in words else "")
        if fault == module: text += " wrong"
        (out / module).parent.mkdir(exist_ok=True)
        (out / f"{module}.olean").write_text(text)
        (out / f"{module}.json").write_text("a record, not compared")
    kind = " stage0" * ("--as-stage0" in words) + " own" * ("--own-seeds" in words)
    (here / f"kind-{out.name}").write_text(kind)
    if fault != "unsaid": print('{"format":"leanforth-build"' + (',"noRecords":"why"' if fault == "unrecorded" else "") + "}")
elif words[0] == "seeds":
    source, out = after("--from"), after("--out"); out.mkdir(); fault = faults.get(out.name)
    for seed in ("Init", "Std", "Lean"):
        lines = [f"lfseed 2 4.35.0 x {seed}"]
        for file in sorted(source.rglob("*.olean")):
            name = ".".join(file.relative_to(source).with_suffix("").parts)
            if name.split(".")[0] == seed:
                lines += [f"M {name} 0", f"F {name}.f {file.read_text().replace(' ', '_')}" + ("_wrong" if fault == name else ""), "R 1"]
        (out / f"{seed.lower()}.seed").write_text("\\n".join(lines + ["end 1 1 0", ""]))
    (out / "seeds.index").write_text("index")
    count, kind = len(list(source.rglob("*.olean"))), here / f"kind-{source.name}"
    kind = kind.read_text() if kind.exists() else ""
    told = {"modules": count, "builtHere": count - (fault == "foreign"), "withOwnSeeds": count * ("own" in kind),
            "asStage0": count * ("stage0" in kind) + (fault == "stage0")}
    print(json.dumps(told))
else:
    fault = faults.get("c2")
    print({"bad": "Bad; NOT PROVED: depends on bad", "refused": "refused: Init.f", "partial": "PARTIAL: 3 left"}.get(
        fault, "sorryAx; NOT PROVED: depends on sorryAx"))
    if fault != "unended":
        print("5 constants of 5 modules accepted in one session, 0 refused; 1 NOT PROVED (an axiom outside the allowlist)")
'''


class Circle(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.top = pathlib.Path(folder.name).resolve()
        self.program, self.out = self.top / "double", self.top / "out"
        self.program.write_text(DOUBLE)
        self.program.chmod(0o755)
        self.faults()
        for name in ("tool/bin", "tool/src/lean", "leans"):
            (self.top / name).mkdir(parents=True)
        (self.top / "tool/bin/lean").write_text("")
        library = self.top / "tool/lib/lean"
        library.mkdir(parents=True)
        subprocess.run([self.program, "build", "-o", library, "--as-stage0"], check=True, stdout=subprocess.DEVNULL)
        subprocess.run([self.program, "seeds", "--from", library, "--out", self.top / "known"], check=True, stdout=subprocess.DEVNULL)
        (library / "Lake.olean").write_text("no part of the three")
        (self.top / "leans/Lean.App.olean").write_text("Lean/App")
        (self.top / "leans/Lean.App.ilean").write_text("not one of LeanForth's parts")
        self.ran()

    def faults(self, *lines):
        (self.top / "faults").write_text("\n".join(lines))

    def ran(self):
        """How many times the double ran since this was asked last."""
        file = self.top / "ran"
        count = len(file.read_text().splitlines()) if file.exists() else 0
        file.unlink(missing_ok=True)
        return count

    def go(self, *more, status=0):
        run = subprocess.run([sys.executable, ROOT / "scripts/own-circle.py", self.out, "--seeds", self.top / "known", "--lean",
                              self.top / "tool/bin/lean", "--gforth", sys.executable, "--leans", self.top / "leans", "--open",
                              "--leanforth", self.program, *more], capture_output=True, text=True)
        self.assertEqual(run.returncode, status, run.stdout + run.stderr)
        return run.stdout

    def lines(self):
        return [json.loads(line) for line in (self.out / "steps.jsonl").read_text().splitlines()]

    def test_the_whole_circle(self):
        self.go()
        lines = self.lines()
        self.assertEqual([line["key"]["step"] for line in lines], list(oc.STEPS))
        self.assertTrue(all(line["asWanted"] and not line["key"]["shutIn"] for line in lines))
        self.assertEqual(lines[4]["differs"], {"Lean.App": ["F Lean.App.f: other lines"]})
        self.assertEqual(self.ran(), 7)
        self.assertEqual(self.go().count("made before, as wanted"), 7)
        self.assertEqual(self.ran(), 0)

    def test_a_difference_stops_it_and_is_named(self):
        for fault, named, steps in (("b1 Std", "b1: NOT AS WANTED: Std.olean", 1), ("s1 Std", "s1: NOT AS WANTED: std.seed", 2),
                                    ("b2 Lean/B", "b2: NOT AS WANTED: Lean/B.olean", 3), ("c2 bad", "Bad; NOT PROVED", 4),
                                    ("s2 Lean.B", "s2: NOT AS WANTED: Lean.B", 5), ("b3 Init", "b3: NOT AS WANTED: Init.olean", 6),
                                    ("s3 Init", "s3: NOT AS WANTED: init.seed", 7),
                                    ("c2 refused", "c2: NOT AS WANTED: refused: Init.f", 4), ("c2 partial", "PARTIAL: 3 left", 4),
                                    ("c2 unended", "c2: NOT AS WANTED: no whole session", 4),
                                    ("s1 foreign", "s1: NOT AS WANTED: builtHere: 4, not 5", 2),
                                    ("s2 stage0", "s2: NOT AS WANTED: asStage0: 1, not 0", 5),
                                    ("b1 unrecorded", "b1: NOT AS WANTED: no records", 1), ("b1 unsaid", "or no whole report", 1),
                                    ("b1 fails", "b1: NOT AS WANTED: status 2", 1)):
            with self.subTest(fault):
                self.out = self.top / fault.replace(" ", "-").replace("/", "-")
                self.faults(fault)
                self.assertIn(named, self.go(status=1))
                self.assertEqual(self.ran(), steps)

    def test_a_module_of_the_list_that_does_not_differ_is_a_fault(self):
        (self.top / "leans/Lean.B.olean").write_text("Lean/B as pinned Lean has it")
        self.assertIn("b2: NOT AS WANTED: Lean/B.olean", self.go(status=1))

    def test_it_goes_on_after_the_step_that_failed(self):
        self.faults("s1 Std")
        self.go(status=1)
        self.faults()
        self.assertIn("b1: made before", self.go("--until", "s1"))
        self.assertEqual(self.ran(), 3)

    def test_its_own_lines_are_not_believed(self):
        self.go("--until", "s1")
        self.ran()
        # A part changed after its step: that step again, and what rests on it is found as it was.
        (self.out / "b1/Std.olean").write_text("other")
        self.go("--until", "s1")
        self.assertEqual(self.ran(), 1)
        # A line of another LeanForth.
        lines = self.lines()
        for line in lines:
            line["key"]["leanforth"] = "0" * 64
        (self.out / "steps.jsonl").write_text("".join(json.dumps(line) + "\n" for line in lines))
        self.go("--until", "s1")
        self.assertEqual(self.ran(), 2)
        # Other options.
        self.go("--until", "b1", "--jobs", "3")
        self.assertEqual(self.ran(), 1)

    def circle(self, **more):
        """One in this process, shut in unless told otherwise."""
        options = {"out": self.out, "seeds": self.top / "known", "lean": self.top / "tool/bin/lean",
                   "gforth": self.top / "forth/bin/gforth", "leans": self.top / "leans", "jobs": 2, "open": False, "until": "b1", "leanforth": self.program, "max_seconds": 9,
                   "max_memory": None, "free": None} | more
        for name in ("forth/bin/gforth", "forth/lib/libgforth.so", "forth/lib/gforth/a.fi", "forth/share/gforth/a.fs"):
            (self.top / name).parent.mkdir(parents=True, exist_ok=True)
            if not (self.top / name).exists():
                (self.top / name).write_text(name)
        with unittest.mock.patch.object(oc.shutil, "which", str):
            return oc.Circle(type("Options", (), options))

    def test_the_key_has_everything_that_a_step_rests_on(self):
        checkout = self.top / "checkout"
        page = "/".join(("docs", "a.md"))   # (in one piece check-doc-links.py takes it for a document of ours)
        for name in ("src/a.fs", "bin/leanforth", "scripts/leanforth-run.sh", page):
            (checkout / name).parent.mkdir(parents=True, exist_ok=True)
            (checkout / name).write_text(name)
        with unittest.mock.patch.object(oc, "ROOT", checkout):
            circle = self.circle()
            shutil.copytree(self.top / "known", self.out / "s1")
            old = {name: circle.key(name) for name in ("b1", "b2")}
            self.assertEqual(old["b1"], circle.key("b1"))
            self.assertNotEqual(old["b1"], self.circle(open=True).key("b1"))
            for name in ("checkout/src/a.fs", "checkout/bin/leanforth", "checkout/scripts/leanforth-run.sh", "forth/bin/gforth",
                         "forth/lib/libgforth.so", "forth/lib/gforth/a.fi", "forth/share/gforth/a.fs", "known/init.seed",
                         "known/seeds.index", "tool/src/lean/Init/New.lean"):
                with self.subTest(name):
                    path = self.top / name
                    text = path.read_text() if path.exists() else None
                    path.parent.mkdir(exist_ok=True)
                    path.write_text("changed")
                    self.assertNotEqual(old["b1"], circle.key("b1"))
                    path.unlink() if text is None else path.write_text(text)
                    self.assertEqual(old["b1"], circle.key("b1"))
            (checkout / page).write_text("no step sees it")
            self.assertEqual(old["b1"], circle.key("b1"))
            self.assertNotIn(str(checkout), circle.shut_in([], []))
            (self.top / "leans/Lean.B.olean").write_text("one more")
            again = self.circle()
            self.assertEqual(old["b1"], again.key("b1"))
            self.assertNotEqual(old["b2"], again.key("b2"))

    def test_what_changes_while_a_step_runs_is_seen(self):
        text = DOUBLE.replace("if words[0] ==", "(here / 'known/init.seed').open('a').write('more')\nif words[0] ==", 1)
        self.program.write_text(text)
        self.assertIn("b1: NOT AS WANTED: what the step rests on changed while it ran", self.go("--until", "b1", status=1))

    def test_a_run_that_was_cut_is_gone_on_with(self):
        self.go("--until", "s1")
        self.ran()
        with open(self.out / "steps.jsonl", "a") as log:
            log.write('{"key": {"st')
        (self.out / "shipped.json").unlink()
        (self.out / "shipped.json.begun").write_text("")
        self.go("--until", "s1")
        self.assertEqual(self.ran(), 0)
        self.assertEqual(len(self.lines()), 2)
        self.assertIn("shipped", self.lines()[0])
        # What a step said counts as what it wrote does.
        with open(self.out / "s1.txt", "a") as said:
            said.write("\n")
        self.go("--until", "s1")
        self.assertEqual(self.ran(), 1)

    def test_what_must_come_out_is_asked_again(self):
        """A list that changed after b2, and a source that changed after b1."""
        self.go("--until", "b2")
        self.ran()
        (self.top / "leans/Lean.B.olean").write_text("Lean/B as pinned Lean has it")
        self.assertIn("b2: NOT AS WANTED: Lean/B.olean", self.go("--until", "b2", status=1))
        self.assertEqual(self.ran(), 1)
        (self.top / "leans/Lean.B.olean").unlink()
        (self.top / "tool/src/lean/Init.lean").write_text("prelude")
        self.go("--until", "s1")
        self.assertEqual(self.ran(), 1)
        # The line and all files as they were, but the shipped ones are others now.
        shipped = json.loads((self.out / "shipped.json").read_text())
        (self.out / "shipped.json").write_text(json.dumps(shipped | {"Init.olean": "other"}))
        self.assertIn("b1: NOT AS WANTED: Init.olean", self.go("--until", "b1", status=1))

    def test_leans_files_in_reach_are_refused(self):
        (self.top / "none").mkdir()
        with unittest.mock.patch.object(oc, "ROOT", self.top / "none"), unittest.mock.patch.object(oc.shutil, "which", str):
            self.assertIsNone(self.circle().leans_files_in_reach())
            self.assertEqual(self.circle(out=self.top / "tool", until="b1").go(), 2)                        # they lie in OUT,
            self.assertEqual(self.circle(gforth=self.top / "tool/bin/gforth").go(), 2)                      # below Gforth's prefix,
            self.assertEqual(self.circle(seeds=self.top / "tool/lib/lean/seeds").go(), 2)                   # around the seeds,
            for name in ("none/.tools", "none/scripts"):                                                    # or in the checkout.
                (self.top / name).mkdir()
                if name == "none/scripts":
                    (self.top / "tool").rename(self.top / "none/scripts/tool")
                    self.assertEqual(self.circle(lean=self.top / "none/scripts/tool/bin/lean").go(), 2)
                else:
                    self.assertEqual(self.circle().go(), 2)
                    (self.top / name).rmdir()
        self.assertEqual(self.ran(), 0)

    def test_a_step_sees_no_file_of_lean_but_the_sources(self):
        circle = self.circle(leans=None)
        for name in oc.STEPS:
            words, seeds, shows = circle.step(name)
            shown = circle.shut_in([], [seeds, *shows])
            self.assertEqual(shown[0], "bwrap")
            self.assertFalse([word for word in shown if word.startswith(str(self.top / "tool")) and word != str(self.top / "tool/src/lean")])
            self.assertFalse([word for word in shown if word == str(ROOT)])
            self.assertEqual("--as-stage0" in words, name == "b1")
            self.assertEqual("--own-seeds" in words, name in ("b3", "s3"))
            self.assertEqual("--max-seconds" in words, name[0] == "b")


class SeedCompare(unittest.TestCase):
    ONE = "lfseed 2 4.35.0 x Init\nM A 0\nI init_A\nF f obj 0\nR 1\nN init f g\nM B 1 A\nF g obj 0\nR 2\nF h obj 0\nR 3\nend 2 3 0\n"

    def told(self, text):
        with tempfile.TemporaryDirectory() as name:
            for folder, init in (("one", self.ONE), ("two", text)):
                (pathlib.Path(name) / folder).mkdir()
                for seed in seed_compare.SEEDS:
                    (pathlib.Path(name) / folder / seed).write_text(init if seed == "init.seed" else self.ONE)
            return seed_compare.seeds_compared(pathlib.Path(name) / "one", pathlib.Path(name) / "two").get("init.seed")

    def test_what_differs_is_named(self):
        for old, new, told in (("R 3", "R 4", {"B": ["F h: other lines"]}), ("I init_A", "I other", {"A": ["M: other lines"]}),
                               ("F h obj 0\nR 3\n", "", {"B": ["F h: only in the first"]}),
                               ("N init f g", "N builtin f g", {"A": ["N init f: only in the first", "N builtin f: only in the second"]}),
                               ("F g obj 0\nR 2\nF h obj 0\nR 3", "F h obj 0\nR 3\nF g obj 0\nR 2",
                                {"B": ["the same declarations in another order"]}),
                               ("M B 1 A", "M C 1 A", {"B": ["only in the first"], "C": ["only in the second"]}),
                               ("end 2 3 0", "end 2 4 0", {"": [": other lines"]})):
            with self.subTest(new):
                self.assertEqual(self.told(self.ONE.replace(old, new)), told)
        self.assertIsNone(self.told(self.ONE))

    def test_no_whole_seed_is_refused(self):
        for text in (self.ONE.replace("seed 2", "seed 1"), self.ONE[:-8], self.ONE.replace("M B", "M A"), self.ONE.replace("M A 0\n", "")):
            with self.subTest(text), self.assertRaises(ValueError):
                self.told(text)


if __name__ == "__main__":
    unittest.main()
