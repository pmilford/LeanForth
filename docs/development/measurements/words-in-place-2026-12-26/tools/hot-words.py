#!/usr/bin/env python3
"""The short words of the checker that a run calls most, and what keeps a hot word a call.

Usage: hot-words.py TREE DIR... [--top 110] [--limit 25] [--layers lib,core,kernel] [--least SHARE]

Each DIR holds the block counts of one run (calls.sh) of the source in TREE. A definition's first block is counted
under the place where its name ends, so that count is the number of its calls. Of the colon words of src/lib, src/core
and src/kernel, those whose body may stand in another word and has at most LIMIT words, words in place counted by their
own bodies, are ranked by the largest share of all calls that they have in one run; TOP of them are printed, then the
words as hot as the last of these that stay calls, with the reason. LAYERS are the folders below src/ whose words are
ranked. A word that TREE defines with macro: or rt-macro: is in place already: it counts by its body in its users and
is not ranked. With --least, every such word with that share or more is printed instead of TOP."""
import argparse
import bisect
import collections
import importlib.util
import pathlib
import re

# What macro: refuses (src/lib/macro.fs), and loops, THROW and EXECUTE, which are left alone here.
UNSAFE = set("""exit ?exit >r r> r@ rdrop 2>r 2r> 2r@ 2rdrop n>r nr> i i' j k do ?do loop +loop -loop leave ?leave
    unloop recurse begin while repeat until again case of endof endcase {: { >l lp@ lp! rp@ sp@ ['] [char] to is [is]
    action-of [ ] literal 2literal postpone [compile] :noname [: ;] does> execute catch throw s" s\\" ." c" abort"
    """.split())


def counted(folder):
    """{(file below src/, line, column): count} of one run."""
    counts = collections.Counter()
    for path in pathlib.Path(folder).glob("run.*"):
        if path.suffix != ".cwd":
            for line in path.read_text().splitlines():
                m = re.fullmatch(r"(?:.*/)?src/(.+):(\d+):(\d+): (\d+)\s*", line)
                if m:
                    counts[m[1], int(m[2]), int(m[3])] += int(m[4])
    return counts


def definitions(tree):
    """(file, line, column, name, body, the word after it, whether it is in place) of every definition below src/."""
    spec = importlib.util.spec_from_file_location("cd", tree / "scripts/check-duplicates.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    for path in sorted((tree / "src").rglob("*.fs")):
        source = module.Source(tree, str(path.relative_to(tree)))
        starts = [0] + [m.end() for m in re.finditer("\n", source.text)]
        for d in source.defs:
            end = source.toks[d.colon + 1][3]
            line = bisect.bisect_right(starts, end)
            after = source.toks[d.semi + 1][0] if d.semi + 1 < len(source.toks) else ""
            yield str(path.relative_to(tree / "src")), line, end - starts[line - 1] + 1, d.name, d.body, after, source.toks[d.colon][0] != ":"


def reason(name, body, after, size, limit):
    """Why a word stays a call, or the empty text."""
    unsafe = sorted({t.split()[0] for t in body} & UNSAFE)
    if unsafe:
        return "holds " + " ".join(unsafe)
    if after in ("immediate", "compile-only"):
        return after
    return "uses its own name" if name in body else f"{size} words" if size > limit else ""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("tree", type=pathlib.Path)
    parser.add_argument("runs", nargs="+")
    parser.add_argument("--top", type=int, default=110)
    parser.add_argument("--limit", type=int, default=25)
    parser.add_argument("--layers", default="lib,core,kernel")
    parser.add_argument("--least", type=float)
    args = parser.parse_args()
    runs = [counted(r) for r in args.runs]
    words = [(f, line, name, body, after, [r[f, line, col] for r in runs], placed)
             for f, line, col, name, body, after, placed in definitions(args.tree)]
    calls = [sum(w[5][i] for w in words) for i in range(len(runs))]
    share = {w[:3]: [100 * n / c for n, c in zip(w[5], calls)] for w in words}
    checker = [w for w in words if w[0].split("/")[0] in args.layers.split(",") and not w[6]]
    fixed = {}
    for w in words:
        if w[6]:
            fixed[w[2]] = sum(fixed.get(t, 1) for t in w[3])
    sizes = dict(fixed)
    for _ in range(2):      # a second pass, for a word defined after its user's file
        placed, left = [], []
        for w in checker:
            f, line, name, body, after, _n, _p = w
            size = sum(sizes.get(t, 1) for t in body)
            why = reason(name, body, after, size, args.limit)
            (left if why else placed).append((max(share[w[:3]]), w, why or size))
        # only the words that are chosen count by their bodies
        chosen = sorted(placed, key=lambda x: -x[0])
        chosen = [x for x in chosen if x[0] >= args.least] if args.least else chosen[:args.top]
        sizes = fixed | {w[2]: size for _s, w, size in chosen}
    row = lambda w: " ".join(f"{s:5.2f}" for s in share[w[:3]])
    print("calls of all words:", *calls)
    print("share of the chosen:", *(f"{sum(share[w[:3]][i] for _s, w, _z in chosen):.1f} %" for i in range(len(runs))))
    for _s, w, size in chosen:
        print(row(w), f"{size:3d}", w[0], w[2])
    print("as hot, and calls:")
    for s, w, why in sorted(left, key=lambda x: -x[0]):
        if s >= chosen[-1][0]:
            print(row(w), w[0], w[2], "|", why)


if __name__ == "__main__":
    main()
