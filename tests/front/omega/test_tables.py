#!/usr/bin/env python3
"""Every constant by-omega's Forth names is declared in omega's slice of Init (batch O1).

The rows of omega's tables (om-row:, om-rw-row:, typed: and ground: in src/front/omega/*.fs:
each row's head, and its lemmas, the words of a row that hold a dot or an underscore or start
with a capital) and every constant name in an s" string of the omega files must be a
declaration of tests/front/omega-slice.ndjson, which pinned Lean cut from Init's export: a name
spelled otherwise than in Init's export (Lean.Omega.Int.ofNat_lt_of_lt, not
Int.ofNat_lt_of_lt; tests/front/omega/lean-names.txt) fails here, not in a proof.
Usage: python3 tests/front/omega/test_tables.py
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
SLICE = ROOT / "tests/front/omega-slice.ndjson"
FILES = sorted((ROOT / "src/front/omega").glob("*.fs")) + [
    ROOT / "src/front/tactics/omega.fs", ROOT / "src/front/meta-tactic/false-or-by-contra.fs"]
ROW = re.compile(r"(?:^|\s)(om-row:|om-rw-row:|typed:|ground:)\s+(.*)$")
STRING = re.compile(r'\bs" ([^"]*)"')
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_.']*$")
# A spec string (linear.fs's om-spec): digits and lower-case letters, or an upper-case kind
# and a field's digit, as S0L0vJ0; no constant's name.
SPEC = re.compile(r"(?:[A-Z][0-9]|[0-9a-z])+$")


def declared(path):
    """The declaration names of an export (lean4export's ndjson: name records, then
    declarations naming them)."""
    names, out = {0: ""}, set()
    for line in path.open(encoding="utf-8"):
        record = json.loads(line)
        if "in" in record:
            part = record.get("str") or record.get("num")
            if part is not None:
                pre = names.get(part["pre"], "?")
                text = part["str"] if "str" in record else str(part["i"])
                names[record["in"]] = f"{pre}.{text}" if pre else text
            continue
        for kind in ("thm", "def", "axiom", "opaque", "quot"):
            if kind in record:
                out.add(names[record[kind]["name"]])
        if "inductive" in record:
            for part in ("types", "ctors", "recs"):
                out.update(names[item["name"]] for item in record["inductive"][part])
    return out


def constant_like(word):
    return bool(NAME.match(word)) and ("." in word or "_" in word or word[0].isupper())


def rows(text):
    """Each table row's words after its defining word, continuation lines joined."""
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if line.lstrip().startswith("\\") or line.lstrip().startswith(":"):
            continue
        match = ROW.search(line)
        if not match:
            continue
        words = match.group(2).split()
        for more in lines[i + 1:]:
            if not more.startswith("  ") or more.lstrip().startswith("\\"):
                break
            words += more.split()
        yield words


def wanted():
    """The constants the files name: (file, name)."""
    for path in FILES:
        text = path.read_text(encoding="utf-8")
        for words in rows(text):
            if words and NAME.match(words[0]):
                yield path, words[0]
            yield from ((path, word) for word in words[1:] if constant_like(word))
        code = "\n".join(line for line in text.splitlines()
                         if not line.lstrip().startswith("\\"))
        for s in STRING.findall(code):
            if s.endswith("_") and constant_like(s):   # a prefix the code appends a digit to
                yield from ((path, s + str(k)) for k in range(10))
            elif constant_like(s) and not SPEC.match(s):
                yield path, s


def main():
    have = declared(SLICE)
    want = list(wanted())
    missing = sorted({(str(path.relative_to(ROOT)), name) for path, name in want
                      if name not in have})
    if len(want) < 150:
        print(f"test_tables: only {len(want)} names found: the reader missed the tables")
        return 1
    if missing:
        for path, name in missing:
            print(f"test_tables: {path}: {name} is not declared in {SLICE.name}")
        return 1
    print(f"test_tables: {len({name for _, name in want})} constants of omega's tables and "
          f"strings, all declared in {SLICE.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
