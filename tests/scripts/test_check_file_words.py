#!/usr/bin/env python3
"""Tests of scripts/check-file-words.py: this tree passes, and throw-away trees with a word that reaches the system
without a row, a row too many, an empty cell, a test or a fault that is not there, are named."""
import importlib.util
import pathlib
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("cfw", ROOT / "scripts/check-file-words.py")
cfw = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cfw)

IO = r'''rt-open
: opened ( c-addr u -- ior ) r/o open-file nip ;
create ways ' opened ,
lf-rt set-current
: io-one ( s -- r ) string-text opened ;
: io-two ( s -- r ) string-text ways @ execute ;
: io-panics ( -- ) out-of-memory ;
: io-pure ( x -- x ) 1+ ; \ open-file in a comment
: out-of-memory ( -- ) s" full" stderr write-file ;
lf-rt-private set-current
: io-hidden ( s -- r ) opened ;
  s" io-spawn" text,  s" 1" text,  s" IO.Process.spawn" text,
'''
LIB = ": size-asked ( c-addr u -- n ) r/o open-file throw file-size throw drop ;\n"
OTHER = ": file-size ( x -- n ) ;\nlf-rt set-current\n: io-own-size ( x -- n ) file-size ;\n: io-by-lib ( s -- n ) size-asked ;\n"
ROW = "| `{}` | what | nothing | nothing | `tests/one.fs` | `a-fault` |\n"


class FileWords(unittest.TestCase):
    def tree(self, table):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = pathlib.Path(folder.name)
        for name, text in (("src/rt/io.fs", IO), ("src/lib/size.fs", LIB), ("src/rt/other.fs", OTHER), ("src/bridge/none.fs", ""),
                           ("tests/one.fs", ""), ("tests/mutants/faults.toml", '[[fault]]\nid = "a-fault"\n'), (cfw.TABLE, table)):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text)
        return root

    def test_this_tree(self):
        self.assertEqual(cfw.problems(ROOT), [])

    def test_words(self):
        """Through a table, a library and the refused operations; not by a panic, a comment or a file's own word of that name."""
        self.assertEqual(sorted(cfw.file_words(self.tree(""))), ["io-by-lib", "io-one", "io-spawn", "io-two"])

    def test_words_behind_a_defer(self):
        """What IS puts there counts, in another file too: a named word, and the body of a :NONAME."""
        root = self.tree("")
        (root / "src/rt/later.fs").write_text("defer way\ndefer other\ndefer idle\nlf-rt set-current\n: io-later ( s -- n ) way ;\n"
                                              ": io-other ( s -- ) other ;\n: io-idle ( -- ) idle ;\n' noop is idle\n")
        (root / "src/bridge/none.fs").write_text("' size-asked is way\n: near ( -- ) ;\n:noname ( s -- ) delete-file drop ; is other\n")
        self.assertEqual(sorted(cfw.file_words(root)), ["io-by-lib", "io-later", "io-one", "io-other", "io-spawn", "io-two"])

    def test_all_rows(self):
        self.assertEqual(cfw.problems(self.tree(ROW.format("io-by-lib` `io-one` `io-spawn` `io-two"))), [])

    def test_a_word_without_a_row(self):
        found = cfw.problems(self.tree(ROW.format("io-by-lib` `io-one` `io-spawn")))
        self.assertEqual(len(found), 1)
        self.assertIn("io-two: Lean code can reach open-file by it, and it has no row", found[0])

    def test_wrong_rows(self):
        good = "io-by-lib` `io-one` `io-spawn` `io-two"
        for row, said in ((ROW.format(good + "` `io-pure"), "io-pure: reaches neither"), (ROW.format(good) + ROW.format("io-one"), "io-one: has two rows"),
                          (ROW.format(good).replace("one.fs", "none.fs"), "no test file tests/none.fs"), (ROW.format(good).replace("a-fault", "b-fault"), "no planted fault b-fault"),
                          (ROW.format(good).replace("`a-fault`", "none:"), "name a test and a fault"), (ROW.format(good).replace("what", ""), "six cells")):
            with self.subTest(said=said):
                self.assertTrue(any(said in line for line in cfw.problems(self.tree(row))), said)


if __name__ == "__main__":
    unittest.main()
