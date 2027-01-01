#!/usr/bin/env python3
"""Every form of Lean's that src/text asks for by its last name stands in the list of whole names.

A row or a question about a form that src/text/own-kinds.fs has no line for is never true: the
form then comes back as Lean text, and `elab` refuses a right text. Run: tests/text/kinds_known.py

With --lean LEAN each whole name of the list is asked of pinned Lean: is it a form, and does a
module declare it. Without --mathlib DIR, a built Mathlib checkout, those under `Lean` alone.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
# Tables of names that are no forms: Lean's words, attributes, options, our own words.
OTHER = {"act-words", "text-signs", "rule-words", "programs", "quiet-attributes", "quiet-options",
         "naming-words", "row-signs", "untold-steps", "bar-words"}
# Last names under `Lean` that need `import Mathlib`.
MATHLIBS = {"clearExceptTactic", "termSort*", "termType*", "initialize_simps_projections",
            "configItem", "negConfigItem", "posConfigItem", "valConfigItem"}
# The forms of the words that rows.fs spells as `itself`: Lean's own text is the word.
ITSELF = {"_": "hole", "?_": "syntheticHole", "..": "ellipsis", "Prop": "prop", "nofun": "nofun", "decl_name%": "declName",
          "unreachable!": "unreachable", "Type*": "termType*", "Sort*": "termSort*"}
BY_ITSELF = {"antiquot", "antiquot_suffix_splice"}  # own-form? knows them without the list


def asked(text):
    """The last names that a source text asks for, with the table or the word."""
    for line in text.splitlines():
        words = re.sub(r"(^|\s)\\ .*", "", line).split()
        if (word := next((w for w in ("these-names", "names-worth") if w in words[1:]), None)) and words[0] != ":":
            at = words.index(word)
            yield from ((words[at - 1], name) for name in words[at + 1:])
        if "has-words" in words[1:]:
            yield words[0], words[words.index("has-words") + 1]
        if words[:3] == ["'", "itself", "spelled"]:
            yield "itself", ITSELF.get(words[3], words[3])
        yield from (("kind-is?", n) for n in re.findall(r's" (\S+)" kind-(?:is|under)\?', line))


def missing(listed, texts):
    known = {name for line in listed.splitlines() if line.startswith("forms: ")
             for name in line.split()[2:]} | BY_ITSELF
    return sorted({(table, name) for text in texts for table, name in asked(text)
                   if table not in OTHER and table != ":" and name not in known})


NOBODYS = "char choice group hygieneInfo interpolatedStrKind null num scientific str".split()  # the parser's own
QUESTION = """open Lean
run_cmd do
  let env ← getEnv
  let kinds := Parser.getSyntaxNodeKinds env
  for parts in asked do
    let name := parts.foldl Name.mkStr Name.anonymous
    let declared := (env.getModuleIdxFor? name).isSome
    unless kinds.contains name && declared do IO.println s!"{name} form={kinds.contains name} declared={declared}"
"""


def listed_names():
    """The whole names of own-kinds.fs, each a list of its parts."""
    for line in (ROOT / "src/text/own-kinds.fs").read_text().splitlines():
        if line.startswith("forms: "):
            prefix, *last = line.split()[1:]
            yield from (([] if prefix == "-" else prefix.split(".")) + [name] for name in last)


def strangers(lean, mathlib=""):
    """What Lean says of the names that are no form or that nobody declares, but for the parser's own."""
    names = [n for n in listed_names() if mathlib or n[0] == "Lean" and n[-1] not in MATHLIBS]
    asked = ",\n".join(json.dumps(n, ensure_ascii=False) for n in names)
    text = f"import {'Mathlib' if mathlib else 'Lean'}\ndef asked : List (List String) := [\n{asked}]\n{QUESTION}"
    env = dict(os.environ)
    if mathlib:
        built = Path(mathlib, ".lake")
        env["LEAN_PATH"] = ":".join(map(str, [built / "build/lib/lean", *sorted(built.glob("packages/*/.lake/build/lib/lean"))]))
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "Asked.lean").write_text(text)
        done = subprocess.run([lean, "-DwarningAsError=true", "Asked.lean"], cwd=folder, env=env, capture_output=True, text=True)
    own = {f"{n} form=true declared=false" for n in NOBODYS}
    found = [line for line in done.stdout.splitlines() if line not in own]
    return found + ([done.stderr or "Lean ended with an error"] if done.returncode else [])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", help="pinned Lean")
    parser.add_argument("--mathlib", default="", help="a built Mathlib checkout, only read")
    options = parser.parse_args()
    assert missing("forms: A one", ["t ' x has-words two\n", 's" one" kind-is? s" three" kind-is?',
                                    "t these-names one four"]) == [
        ("kind-is?", "three"), ("t", "four"), ("t", "two")]
    listed = (ROOT / "src/text/own-kinds.fs").read_text()
    files = sorted((ROOT / "src/text").glob("*.fs")) + sorted((ROOT / "src/cli").glob("*text*.fs"))
    found = missing(listed, [f.read_text() for f in files])
    for table, name in found:
        print(f"{name} (asked by {table}) has no line `forms:` in src/text/own-kinds.fs")
    told = strangers(options.lean, options.mathlib) if options.lean else []
    for line in told:
        print(f"src/text/own-kinds.fs: {line}")
    if found or told:
        sys.exit(1)
    print("tests/text/kinds_known.py: all tests passed")


if __name__ == "__main__":
    main()
