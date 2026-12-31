#!/usr/bin/env python3
"""Every form of Lean's that src/text asks for by its last name stands in the list of whole names.

A row or a question about a form that src/text/own-kinds.fs has no line for is never true: the
form then comes back as Lean text, and `elab` refuses a right text. Run: tests/text/kinds_known.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
# Tables of names that are no forms: Lean's words, attributes, options, our own words.
OTHER = {"act-words", "text-signs", "rule-words", "programs", "quiet-attributes", "quiet-options"}
BY_ITSELF = {"antiquot"}  # own-form? knows it without the list


def asked(text):
    """The last names that a source text asks for, with the table or the word."""
    for line in text.splitlines():
        words = re.sub(r"(^|\s)\\ .*", "", line).split()
        if "these-names" in words[1:]:
            at = words.index("these-names")
            yield from ((words[at - 1], name) for name in words[at + 1:])
        if "has-words" in words[1:]:
            yield words[0], words[words.index("has-words") + 1]
        yield from (("kind-is?", n) for n in re.findall(r's" (\S+)" kind-(?:is|under)\?', line))


def missing(listed, texts):
    known = {name for line in listed.splitlines() if line.startswith("forms: ")
             for name in line.split()[2:]} | BY_ITSELF
    return sorted({(table, name) for text in texts for table, name in asked(text)
                   if table not in OTHER and table != ":" and name not in known})


def main():
    assert missing("forms: A one", ["t ' x has-words two\n", 's" one" kind-is? s" three" kind-is?',
                                    "t these-names one four"]) == [
        ("kind-is?", "three"), ("t", "four"), ("t", "two")]
    listed = (ROOT / "src/text/own-kinds.fs").read_text()
    files = sorted((ROOT / "src/text").glob("*.fs")) + sorted((ROOT / "src/cli").glob("*text*.fs"))
    found = missing(listed, [f.read_text() for f in files])
    for table, name in found:
        print(f"{name} (asked by {table}) has no line `forms:` in src/text/own-kinds.fs")
    if found:
        sys.exit(1)
    print("tests/text/kinds_known.py: all tests passed")


if __name__ == "__main__":
    main()
