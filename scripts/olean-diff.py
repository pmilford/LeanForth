#!/usr/bin/env python3
"""Where two module files of Lean 4.35.0 first differ: scripts/olean-diff.py OURS.olean LEANS.olean

Both are read with the parts that lie beside them (.olean.server, .olean.private, and .ir.sig
with .ir), as docs/development/MODULE_FILES.md describes the format, and walked side by side from
their roots. For each part it says one of:
  the same bytes
  other contents: the path of the first differences, by constant, or by extension and entry
  only sharing: equal contents, but an object that one file holds once and the other more often,
    or in another order: the first object of the file that differs, and its path in each
A development tool (docs/design/OWN_BUILD.md, slice 2); no verdict of LeanForth's uses it.
Exit status: 0 all the same, 1 a difference, 2 a file that cannot be read.
"""
import argparse, pathlib, struct, sys

HEADER = 88
CLOSURE, ARRAY, SARRAY, STRING, MPZ, THUNK, TASK, REF, PROMISE = 245, 246, 248, 249, 250, 251, 252, 253, 244
MODULE_DATA = ("isModule", "imports", "constNames", "constants", "extraConstNames", "entries")
SHOWN = 5   # differences named in one part


class Region:
    """The parts of one chain, addressed as they were saved."""

    def __init__(self, files):
        self.parts = []
        for file in files:
            data = file.read_bytes()
            if data[:5] != b"olean" or data[5] != 2:
                raise ValueError(f"{file}: no module file of version 2")
            base, root = struct.unpack_from("<QQ", data, 80)
            self.parts.append((base, data, root))
        self.memo = {}

    def at(self, p):
        for base, data, _ in self.parts:
            if base <= p < base + len(data):
                return data, p - base
        raise ValueError(f"pointer {p:#x} outside every part")

    def object(self, p):
        """(what it is beside its fields, its fields, its size)"""
        if p in self.memo:
            return self.memo[p]
        data, o = self.at(p)
        _, cs, other, tag = struct.unpack_from("<IHBB", data, o)

        def cells(at, n):
            return struct.unpack_from(f"<{n}Q", data, o + at)

        if tag < PROMISE:
            view = ((tag, other, data[o + 8 + 8 * other:o + cs]), cells(8, other), cs)
        elif tag == ARRAY:
            n = cells(8, 1)[0]
            view = ((tag, n), cells(24, n), 24 + 8 * n)
        elif tag == SARRAY:
            n = cells(8, 1)[0] * other
            view = ((tag, other, data[o + 24:o + 24 + n]), (), 24 + n)
        elif tag == STRING:
            n, _, length = cells(8, 3)
            view = ((tag, length, data[o + 32:o + 32 + n]), (), 32 + n)
        elif tag == MPZ:
            alloc, size = struct.unpack_from("<ii", data, o + 8)
            view = ((tag, size, data[o + 24:o + 24 + 8 * abs(size)]), (), 24 + 8 * abs(size))
        elif tag in (THUNK, TASK):
            view = ((tag,), cells(8, 1), 24)
        elif tag in (REF, PROMISE):
            view = ((tag,), cells(8, 1), 16)
        else:
            raise ValueError(f"an object of tag {tag} at {p:#x}")
        self.memo[p] = view
        return view

    def objects(self, k):
        """The addresses of part k's objects, in the file's order."""
        base, data, _ = self.parts[k]
        o = HEADER + 8
        while o < len(data):
            yield base + o
            o += -(-self.object(base + o)[2] // 8) * 8

    def text(self, p, depth=4):
        """A name, a string, a number, else the object's kind."""
        if p & 1:
            return str(p >> 1)
        what, fields, _ = self.object(p)
        if what[0] == STRING:
            return repr(what[2][:-1].decode(errors="replace"))[:60]
        name = self.name(p)
        if name is not None:
            return f"`{name}"
        if what[0] == ARRAY:
            return f"an array of {what[1]}"
        if what[0] > PROMISE or not depth:
            return f"tag {what[0]}"
        return f"constructor {what[0]}({', '.join(self.text(f, depth - 1) for f in fields)})"[:200]

    def name(self, p):
        """A Name's text (its hash is its only scalar field), or None."""
        parts = []
        while not p & 1:
            what, fields, _ = self.object(p)
            if what[0] not in (1, 2) or len(fields) != 2 or len(what) != 3 or len(what[2]) != 8:
                return None
            last = fields[1]
            if what[0] == 1:
                if last & 1 or self.object(last)[0][0] != STRING:
                    return None
                parts.append(self.object(last)[0][2][:-1].decode(errors="replace"))
            else:
                if not last & 1:
                    return None
                parts.append(str(last >> 1))
            p = fields[0]
        return ".".join(reversed(parts)) if parts and p == 1 else None


def step(region, path, p, i):
    """The path of p's i-th field, named where ModuleData's shape says what it is."""
    fields = region.object(p)[1]
    if path == ("root",) and len(fields) == len(MODULE_DATA) - 1:
        return path + (MODULE_DATA[i + 1],)
    if path[-1] in ("constants", "entries") and len(path) == 2:
        entry = region.object(fields[i])[1]
        if path[-1] == "entries":
            return path + (f"{region.name(entry[0])}",)
        value = region.object(entry[0])[1]
        while value and region.name(value[0]) is None:   # ConstantInfo, its value, ConstantVal
            value = region.object(value[0])[1]
        return path + (f"{region.name(value[0])}" if value else str(i),)
    return path + (i,)


def contents(a, b, pa, pb):
    """The paths of the first differences of content, walked side by side."""
    seen, found, above = set(), [], []
    todo = [(pa, pb, ("root",))]
    while todo and len(found) < SHOWN:
        p, q, path = todo.pop()
        if p & 1 or q & 1:
            if p != q:
                found.append((path, a.text(p), b.text(q)))
            continue
        if (p, q) in seen:
            continue
        seen.add((p, q))
        (what, fields, _), (what2, fields2, _) = a.object(p), b.object(q)
        names = a.name(p), b.name(q)
        if None not in names and names[0] != names[1]:
            found.append((path, a.text(p), b.text(q)))
            continue
        if what != what2:
            if len(fields) != len(fields2) or what[0] >= PROMISE or what[:2] != what2[:2]:
                found.append((path, a.text(p), b.text(q)))
                continue
            if not above:     # only its numbers: a term's keep the hash of what it holds, so look below first
                above.append((path, f"other numbers in {a.text(p)}", b.text(q)))
        todo.extend((fields[i], fields2[i], step(a, path, p, i)) for i in reversed(range(len(fields))))
    return found or above


def path_to(region, root, wanted):
    """The first path from the root to the object at an address."""
    seen, todo = set(), [(root, ("root",))]
    while todo:
        p, path = todo.pop()
        if p == wanted:
            return path
        if p & 1 or p in seen:
            continue
        seen.add(p)
        fields = region.object(p)[1]
        todo.extend((fields[i], step(region, path, p, i)) for i in reversed(range(len(fields))))
    return ("not reached from this part's root",)


def shown(path):
    return "/".join(map(str, path))


def sharing(a, b, k):
    ours, leans = list(a.objects(k)), list(b.objects(k))
    print(f"    only sharing: {len(ours)} objects, Lean's {len(leans)}")
    base = a.parts[k][0], b.parts[k][0]
    for p, q in zip(ours, leans):
        (what, fields, _), (what2, fields2, _) = a.object(p), b.object(q)
        if p - base[0] == q - base[1] and what == what2 and fields == fields2:
            continue
        for region, address, whose in ((a, p, "ours"), (b, q, "Lean's")):
            print(f"    first other object, {whose}, at {address - region.parts[k][0]}: {region.text(address)}")
            print(f"      {shown(path_to(region, region.parts[k][2], address))}")
        return
    print("    one file ends before the other")


def chain(first, others):
    return [first] + [file for file in others if file.exists()]


def compare(ours, leans):
    a, b = Region(ours), Region(leans)
    differs = len(ours) != len(leans)
    if differs:
        print(f"{ours[0].name}: {len(ours)} parts, Lean's {len(leans)}")
    for k in range(min(len(ours), len(leans))):
        if a.parts[k][1] == b.parts[k][1]:
            print(f"{ours[k].name}: the same bytes ({len(a.parts[k][1])})")
            continue
        differs = True
        print(f"{ours[k].name}: {len(a.parts[k][1])} bytes, Lean's {len(b.parts[k][1])}")
        found = contents(a, b, a.parts[k][2], b.parts[k][2])
        for path, one, other in found:
            print(f"    other contents: {shown(path)}\n      ours:   {one}\n      Lean's: {other}")
        if not found:
            sharing(a, b, k)
    return differs


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("ours", type=pathlib.Path)
    parser.add_argument("leans", type=pathlib.Path)
    options = parser.parse_args()
    try:
        differs = False
        for beside, rest in ((".olean", (".olean.server", ".olean.private")), (".ir.sig", (".ir",))):
            files = [chain(file.with_suffix(beside), [file.with_suffix(end) for end in rest])
                     for file in (options.ours, options.leans)]
            if files[0][0].exists() or files[1][0].exists():
                differs |= compare(*files)
    except (OSError, ValueError, struct.error) as error:
        print(f"olean-diff: {error}", file=sys.stderr)
        return 2
    return 1 if differs else 0


if __name__ == "__main__":
    sys.exit(main())
