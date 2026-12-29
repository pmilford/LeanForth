"""A copy of LeanForth in which one word of the source answers otherwise: the other setting of a default that is one word."""
import pathlib
import re
import shutil

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent


def program_with(program, file, word, flag):
    """PROGRAM, a new folder, gets bin/, scripts/ and src/, and in FILE `: WORD ( -- flag ) FLAG ;`, whatever stood there."""
    for part in ("bin", "scripts", "src"):
        shutil.copytree(ROOT / part, program / part, symlinks=True)
    source = program / file
    text, found = re.subn(rf"(?m)^: {re.escape(word)} \( -- flag \) (true|false) ;$",
                          f": {word} ( -- flag ) {'true' if flag else 'false'} ;", source.read_text())
    assert found == 1, f"{file} has not one {word}"
    source.write_text(text)
    return program
