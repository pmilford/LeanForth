#!/usr/bin/env python3
"""Tests of scripts/check-doc-links.py: broken links and paths, and empty documents, are problems."""
import importlib.util
import pathlib
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("cdl", ROOT / "scripts/check-doc-links.py")
cdl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cdl)


class Problems(unittest.TestCase):
    def problems(self, name, text):
        with tempfile.TemporaryDirectory() as d:
            (pathlib.Path(d) / "there.md").write_text("text\n", encoding="utf-8")
            path = pathlib.Path(d) / name
            path.write_text(text, encoding="utf-8")
            return [p.removeprefix(f"{path}: ") for p in cdl.broken_references(str(path))]

    def test_empty_document(self):
        for text in ("", "\n", " \n\t\n"):
            self.assertEqual(self.problems("a.md", text), ["empty document"], repr(text))

    def test_empty_source_is_no_document(self):
        self.assertEqual(self.problems("__init__.py", ""), [])

    def test_links(self):
        self.assertEqual(self.problems("a.md", "[x](there.md#part)\n"), [])
        self.assertEqual(self.problems("a.md", "[x](gone.md)\n"), ["broken link (gone.md)"])

    def test_paths(self):
        missing = "docs/" + "gone.md"
        self.assertEqual(self.problems("a.fs", f"\\ see {missing}\n"), [f"missing path {missing}"])


if __name__ == "__main__":
    unittest.main()
