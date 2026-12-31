#!/usr/bin/env python3
"""Who can let a module file go without a look (ADR 0039, C2), and that no command maps one (ADR 0038): on the source text of
every file under src/.

region.fs asks whether a file is known to be good only when somebody gave it whom to ask. The words that give that, and the one that
marks a file as believed, may be named by these files alone; comments apart, in any spelling that Gforth reads as the word.
Mapping is switched off, and the list with it, which holds for mapped files alone: outside region-map.fs `regions-map` stands only after `false`.
No option, variable or file is asked, so none can switch it on.

  python3 tests/core/check_believing.py [FOLDER]     (FOLDER in place of src/: for its test)
"""
import pathlib, re, sys

ALLOWED = {
    "known-good!": {"rt/region.fs", "cli/parts-known.fs"},
    "map-believed!": {"rt/region-map.fs", "rt/region.fs"},
    "parts-on": {"cli/parts-known.fs", "cli/kept-run.fs"},
    "modules-begun": {"cli/kept-run.fs", "cli/elab-all.fs"},
    "maps-wanted": {"rt/region-map.fs"},
    "regions-map": {"rt/region-map.fs", "cli/elab.fs", "cli/warm.fs"},
}
# The fields behind them: no other file writes one.
FIELDS = {"kn-ask": {"rt/region.fs"}, "mapped-believed": {"rt/region-map.fs"}, "pn-believes": {"cli/parts-known.fs"}}


def tokens(text):
    for line in text.splitlines():
        for token in line.split():
            if token == "\\":
                break
            yield token.lower()


def faults(folder):
    found = []
    allowed = {**ALLOWED, **FIELDS}
    for path in sorted(folder.rglob("*.fs")):
        name = path.relative_to(folder).as_posix()
        before = ""
        for token in tokens(path.read_text()):
            word = re.sub(r"^(`+|.*:(?=.))", "", token)
            if word in allowed and name not in allowed[word]:
                found.append(f"{name}: names {word}")
            elif word == "regions-map" and before != "false" and name != "rt/region-map.fs":
                found.append(f"{name}: maps module files")
            before = token
    text = (folder / "cli/elab-all.fs").read_text()
    if "keeps? if may-believe? modules-begun then" not in text:
        found.append("cli/elab-all.fs: `warm` must not believe: modules-begun is not told so")
    return found


if __name__ == "__main__":
    wrong = faults(pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[2] / "src")
    print("\n".join(wrong) if wrong else "only cli/parts-known.fs lets a module file go without a look")
    sys.exit(1 if wrong else 0)
