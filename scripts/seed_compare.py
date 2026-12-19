#!/usr/bin/env python3
"""Compare what LeanForth's IL depends on between two Lean versions (development only).

  python3 scripts/seed_compare.py --lean OLD_PREFIX NEW_PREFIX [--seed OLD.seed NEW.seed]

OLD_PREFIX and NEW_PREFIX are two toolchain folders (the folder holding bin/lean, src/lean and
include/lean). The script prints, for each, what changed:

- the IR data type: the constructors of IRType, Arg, LitVal, CtorInfo, Expr, Param, Alt, FnBody and
  Decl in src/lean/Lean/Compiler/IR/Basic.lean (the forms src/il/il.fs and the seed file encode);
- the object layout of include/lean/lean.h: the lean_object header fields, the tags
  (LeanMaxCtorTag .. LeanReserved), LEAN_MAX_SMALL_OBJECT_SIZE and LEAN_MAX_SMALL_NAT, and the names of
  its static inline functions (the runtime word set lf-rt is named after them);
- with --seed: the extern C names (E records) and the init facts (N records) of the two seed files.

Exit 0 when nothing differs, 1 when something does (docs/development/SEED.md, "A new Lean version",
step 5 says what to do then), 4 for a wrong command line or an unreadable file.
"""
import re
import sys

TYPES = ["IRType", "Arg", "LitVal", "CtorInfo", "Expr", "Param", "Alt", "FnBody", "Decl"]


def ir_forms(prefix):
    """Constructor or field lines of each IR type, without comments and spacing."""
    text = open(f"{prefix}/src/lean/Lean/Compiler/IR/Basic.lean", encoding="utf-8").read()
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    forms = {}
    for name in TYPES:
        m = re.search(rf"^(inductive|structure) {name}\b.*?\n((?:  .*\n|\n)*)", text, re.M)
        lines = [] if m is None else m.group(2).splitlines()
        forms[name] = [" ".join(l.split("--")[0].split()) for l in lines
                       if l.strip() and not l.strip().startswith(("deriving", "--"))]
    return forms


def lean_h(prefix):
    """The layout facts and the static inline function names of lean.h."""
    text = open(f"{prefix}/include/lean/lean.h", encoding="utf-8").read()
    facts = []
    m = re.search(r"typedef struct \{(.*?)\} lean_object;", text, re.S)
    facts.append("lean_object: " + " ".join((m.group(1) if m else "?").split()))
    for key in ["LeanMaxCtorTag", "LeanPromise", "LeanClosure", "LeanArray", "LeanStructArray",
                "LeanScalarArray", "LeanString", "LeanMPZ", "LeanThunk", "LeanTask", "LeanRef",
                "LeanExternal", "LeanReserved", "LEAN_MAX_SMALL_OBJECT_SIZE", "LEAN_MAX_SMALL_NAT"]:
        m = re.search(rf"#define {key}\s+(.*)", text)
        facts.append(f"{key} {m.group(1).strip() if m else '?'}")
    names = sorted(set(re.findall(r"static inline [^(]*?\b(lean_\w+)\s*\(", text)))
    return facts, names


def seed_facts(path):
    externs, inits = set(), set()
    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.startswith("E "):
                fields = line.split()
                n = int(fields[3])
                externs.add(fields[1] + " " + " ".join(fields[4 + 3 * n:]))
            elif line.startswith("N "):
                inits.add(line.strip())
    return externs, inits


def show(title, old, new):
    gone, added = sorted(set(old) - set(new)), sorted(set(new) - set(old))
    if not gone and not added:
        print(f"{title}: unchanged ({len(set(new))})")
        return False
    print(f"{title}: {len(gone)} gone, {len(added)} new")
    for x in gone[:50]:
        print(f"  - {x}")
    for x in added[:50]:
        print(f"  + {x}")
    return True


def main(argv):
    try:
        i = argv.index("--lean")
        old, new = argv[i + 1], argv[i + 2]
    except (ValueError, IndexError):
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        return 4
    try:
        changed = False
        a, b = ir_forms(old), ir_forms(new)
        for name in TYPES:
            changed |= show(f"IR {name}", a[name], b[name])
        (fa, na), (fb, nb) = lean_h(old), lean_h(new)
        changed |= show("lean.h layout", fa, fb)
        changed |= show("lean.h inline functions", na, nb)
        if "--seed" in argv:
            j = argv.index("--seed")
            (ea, ia), (eb, ib) = seed_facts(argv[j + 1]), seed_facts(argv[j + 2])
            changed |= show("extern C names", ea, eb)
            changed |= show("init facts", ia, ib)
    except (OSError, IndexError) as e:
        print(f"seed_compare: {e}", file=sys.stderr)
        return 4
    return 1 if changed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
