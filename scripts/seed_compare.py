#!/usr/bin/env python3
"""Where two sets of LeanForth's seeds differ: scripts/seed_compare.py DIR1 DIR2

Both folders have init.seed, std.seed and lean.seed (docs/development/SEED.md, "The seed file"). Named are each module that only
one has or whose records differ, and in it each declaration (a record F, E, Q, N, B or Y with the lines after it) that differs,
that only one has, or that stands in another place. The index is not looked at: it is made from the three.
A development tool (docs/design/OWN_CIRCLE.md, section 2). Exit status: 0 the same, 1 a difference, 2 a file that cannot be read.
"""
import argparse, pathlib, sys

SEEDS = ("init.seed", "std.seed", "lean.seed")
BEGINS = "FEQNBY"   # the records that begin something of their own; what else comes goes with the record before it


def modules(path):
    """{module: {(record, name): its lines}}, in the file's order; the file's first and last line under no name."""
    lines = path.read_text(encoding="utf-8", errors="surrogateescape").split("\n")
    if not lines[0].startswith("lfseed 2 ") or lines[-1] or not lines[-2].startswith("end "):
        raise ValueError(f"{path}: no whole seed file of format 2")
    whole = {"": {("", ""): [lines[0], lines[-2]]}}
    for line in lines[1:-2]:
        letter, _, rest = line.partition(" ")
        if letter == "M":
            name = rest.split(" ")[0]
            if name in whole:
                raise ValueError(f"{path}: the module {name} twice")
            records = whole[name] = {}
            block = records["M", ""] = []
        elif len(whole) == 1:
            raise ValueError(f"{path}: a record before the first module")
        elif letter in BEGINS:
            kind = letter + (" " + rest.split(" ")[0] if letter == "N" else "")
            block = records.setdefault((kind, rest.split(" ")[letter == "N"]), [])
        block.append(line)
    return whole


def compared(one, two):
    """{module: what differs in it}, for two such readings of a file."""
    found = {}
    for name in [*one, *(name for name in two if name not in one)]:
        if name not in two or name not in one:
            found[name] = ["only in the " + ("first" if name in one else "second")]
        elif list(one[name].items()) != list(two[name].items()):
            a, b = one[name], two[name]
            told = [f"{kind} {of}".strip() + (": other lines" if (kind, of) in a and (kind, of) in b else
                                              ": only in the " + ("first" if (kind, of) in a else "second"))
                    for kind, of in [*a, *(key for key in b if key not in a)] if a.get((kind, of)) != b.get((kind, of))]
            found[name] = told or ["the same declarations in another order"]
    if list(one) != list(two) and not found:
        found[""] = ["the same modules in another order"]
    return found


def seeds_compared(first, second):
    """{seed file: {module: what differs}}, for the files that differ."""
    found = {}
    for name in SEEDS:
        one, two = pathlib.Path(first) / name, pathlib.Path(second) / name
        if one.read_bytes() != two.read_bytes():
            found[name] = compared(modules(one), modules(two)) or {"": ["the lines of a module stand in another order"]}
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("first")
    parser.add_argument("second")
    options = parser.parse_args()
    try:
        found = seeds_compared(options.first, options.second)
    except (OSError, ValueError) as error:
        print(f"seed_compare: {error}", file=sys.stderr)
        return 2
    for file, differing in found.items():
        for module, told in differing.items():
            for what in told:
                print(f"{file}: {module or 'the whole file'}: {what}")
    print(f"seeds: {'the same' if not found else str(sum(map(len, found.values()))) + ' modules differ'}")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
