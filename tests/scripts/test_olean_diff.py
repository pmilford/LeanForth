#!/usr/bin/env python3
"""scripts/olean-diff.py names where two module files differ, on private copies of a small module of pinned Lean's."""
import importlib.util, pathlib, shutil, struct, subprocess, sys, tempfile, unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOL = ROOT / "scripts/olean-diff.py"
FIXTURE = ROOT / "tests/rt/fixtures/RegionFixture.olean"
ENDS = ("", ".server", ".private")
spec = importlib.util.spec_from_file_location("olean_diff", TOOL)
od = importlib.util.module_from_spec(spec)
spec.loader.exec_module(od)


class OleanDiff(unittest.TestCase):
    def setUp(self):
        self.folder = tempfile.TemporaryDirectory()
        self.addCleanup(self.folder.cleanup)
        self.ours = pathlib.Path(self.folder.name) / "Ours.olean"
        for end in ENDS:
            shutil.copyfile(f"{FIXTURE}{end}", f"{self.ours}{end}")

    def said(self, status):
        run = subprocess.run([sys.executable, str(TOOL), str(self.ours), str(FIXTURE)], capture_output=True, text=True)
        self.assertEqual(run.returncode, status, run.stdout + run.stderr)
        return run.stdout + run.stderr

    def string_field(self):
        """(where a constructor's field that points to a string lies in the first part, the string's place)"""
        region = od.Region([self.ours])
        base = region.parts[0][0]
        for p in region.objects(0):
            what, fields, _ = region.object(p)
            for i, f in enumerate(fields):
                if what[0] < od.PROMISE and not f & 1 and region.object(f)[0][0] == od.STRING:
                    return p - base + 8 + 8 * i, f - base
        raise AssertionError("no string in the fixture")

    def test_the_same_files(self):
        said = self.said(0)
        self.assertEqual(said.count("the same bytes"), 3, said)

    def test_another_letter_is_named_with_its_path(self):
        data = bytearray(self.ours.read_bytes())
        _, string = self.string_field()
        data[string + 32] ^= 1
        self.ours.write_bytes(data)
        said = self.said(1)
        self.assertIn("other contents: root/", said)
        self.assertNotIn("other numbers", said)
        self.assertEqual(said.count("the same bytes"), 2, said)

    def test_other_numbers_alone_are_named(self):
        data = bytearray(self.ours.read_bytes())
        region = od.Region([self.ours])
        base = region.parts[0][0]
        name = next(p for p in region.objects(0) if region.name(p))     # a Name: its hash is after its two fields
        data[name - base + 24] ^= 1
        self.ours.write_bytes(data)
        self.assertIn("other numbers in", self.said(1))

    def test_a_string_held_twice_is_a_difference_of_sharing(self):
        data = bytearray(self.ours.read_bytes())
        field, string = self.string_field()
        size = od.Region([self.ours]).object(od.Region([self.ours]).parts[0][0] + string)[2]
        copy = len(data)
        data += data[string:string + -(-size // 8) * 8]
        struct.pack_into("<Q", data, field, struct.unpack_from("<Q", data, 80)[0] + copy)
        self.ours.write_bytes(data)
        said = self.said(1)
        self.assertIn("only sharing", said)
        self.assertNotIn("other contents", said)

    def test_a_part_that_is_missing(self):
        pathlib.Path(f"{self.ours}.private").unlink()
        self.assertIn("2 parts, Lean's 3", self.said(1))

    def test_no_module_file(self):
        self.ours.write_bytes(b"no module file at all")
        self.assertIn("olean-diff:", self.said(2))
        self.ours.write_bytes(FIXTURE.read_bytes()[:200])
        self.assertIn("olean-diff:", self.said(2))


if __name__ == "__main__":
    unittest.main()
