#!/usr/bin/env python3
"""Whether the index beside the seeds says what is in the seeds, by a reader of its own (ADR 0036; ADR 0040, "--final by the index").

  python3 tests/elab/seed_index_rows.py DIR

LeanForth takes one index, by its SHA-256 (src/il/seed-pins.fs), and even a final run reads Lean's functions by it. That this one
index is right is a fact about four fixed files, checked here once for all: every row (the hash of a function's name and of its
text, its place, whether it is a closed term) and every other record, made from DIR's three seeds and compared with DIR's index,
byte for byte. Nothing of LeanForth is used, neither its reader (src/il/seed-read.fs) nor the maker (index-make.fs), only the form
that src/il/seed-index.fs describes. The files are those that the source names: their SHA-256 (the index's is that of its header,
which has those of its sections) are the ones in src/il/seed-pins.fs. Then a changed size, place, letter and row must each be found. Takes a minute or two.
"""
import hashlib, pathlib, re, struct, sys

SEEDS = ("init.seed", "std.seed", "lean.seed")
MASK, MIX = (1 << 64) - 1, 0xC6A4A7935BD1E995
HEADER = 4096                                       # bytes of the index's header, whose SHA-256 stands for the index
PINS = pathlib.Path(__file__).resolve().parents[2] / "src/il/seed-pins.fs"
TABLE, ENTRY, ROW = 24 + 64 + 8, 64, 24   # the header's table of sections; bytes of its entries and of a row
ENDS = {b"R", b"G", b"Z"}                           # the lines that end a branch of a body


def murmur(text, seed):
    """murmur64a of the bytes."""
    whole = len(text) >> 3
    h = seed ^ (len(text) * MIX & MASK)
    for k in struct.unpack_from(f"<{whole}Q", text):
        k = k * MIX & MASK
        h = (h ^ ((k ^ (k >> 47)) * MIX & MASK)) * MIX & MASK
    if len(text) & 7:
        h = (h ^ int.from_bytes(text[whole * 8:], "little")) * MIX & MASK
    h = (h ^ (h >> 47)) * MIX & MASK
    return h ^ (h >> 47)


def name_hash(line, field):
    """The hash of the name in that field of a record, from 0: %XX stands for a byte, a lone % for the empty name."""
    word = line.split(b" ")[field]
    name = b"" if word == b"%" else re.sub(rb"%([0-9A-Fa-f]{2})", lambda m: bytes([int(m[1], 16)]), word)
    return murmur(name, 0)


def body_end(lines, at):
    """The line after the body of the F record that begins at line AT, and the hash of all its lines."""
    h, branches = murmur(lines[at], 0), 1
    while branches:
        at += 1
        line = lines[at]
        h, kind = murmur(line, h), line[:1]
        if kind == b"J":
            branches += 1
        elif kind in ENDS:
            branches -= 1
        elif kind == b"C":
            branches += int(line.rsplit(b" ", 1)[1]) - 1
    return at + 1, h


def read(text, number):
    """The rows [name, text, place], the hashes of the closed terms and the other records of one seed."""
    lines, rows, closed, others, late = text.split(b"\n"), [], set(), [], []
    others.append(lines[0])
    at, offset = 1, len(lines[0]) + 1
    while not lines[at].startswith(b"end "):
        line, after = lines[at], at + 1
        kind = line[:1]
        if kind == b"F":
            after, h = body_end(lines, at)
            rows.append([name_hash(line, 1), h, offset << 3 | number])
        elif kind == b"L":
            closed.add(name_hash(line, 1))
        elif kind == b"N":
            late.append((name_hash(line, 2), line))
        elif kind != b"Q":
            others.append(line)
        offset += sum(len(one) + 1 for one in lines[at:after])
        at = after
    if lines[at + 1:] != [b""]:
        raise SystemExit(f"{SEEDS[number]}: text after its end line")
    place = {row[0]: row[2] for row in rows}
    others += [line for _, line in sorted(late, key=lambda one: place[one[0]])]
    end = lines[at].split(b" ")
    end[2] = b"0"
    return rows, closed, b"\n".join(others + [b" ".join(end), b""])


def made(texts):
    """The five sections that these seeds must have."""
    marks, rows, closed, others = b"", [], set(), []
    for number, text in enumerate(texts):
        own, terms, rest = read(text, number)
        marks += struct.pack("<2Q", 0, len(text)) + hashlib.sha256(text).digest()
        rows, closed = rows + own, closed | terms
        others.append(rest)
    if len({row[0] for row in rows}) != len(rows):
        raise SystemExit("two functions whose names have one hash")
    packed = b"".join(struct.pack("<3Q", name, text, place | (4 if name in closed else 0)) for name, text, place in sorted(rows))
    return [marks, packed, *others]


def sections(index):
    """The bytes of the index's five sections."""
    places = [struct.unpack_from("<2Q", index, TABLE + ENTRY * k + 16) for k in range(5)]
    return [index[at:at + size] for at, size in places]


def wrong(index, right):
    """The numbers of the sections that are not as they must be."""
    return [k for k, (is_, must) in enumerate(zip(sections(index), right)) if is_ != must]


def main():
    folder = pathlib.Path(sys.argv[1])
    index = (folder / "seeds.index").read_bytes()
    texts = [(folder / name).read_bytes() for name in SEEDS]
    pins = re.findall(r'^s" ([0-9a-f]{64})" digest,', PINS.read_text(), re.M)
    if pins != [hashlib.sha256(one).hexdigest() for one in (*texts, index[:HEADER])]:
        print(f"seed index: these files are not the ones that {PINS.name} names")
        return 1
    right = made(texts)
    bad = wrong(index, right)
    if bad:
        print(f"seed index: NOT what the seeds say, sections {bad}")
        return 1
    starts = [struct.unpack_from("<Q", index, TABLE + ENTRY * k + 16)[0] for k in range(5)]
    planted = {"a size": (0, starts[0] + 8), "a place": (1, starts[1] + ROW * 1000 + 16), "a text": (1, starts[1] + ROW * 200000 + 8),
               "a letter of another record": (4, starts[4] + 100000)}
    for what, (section, at) in planted.items():
        if wrong(index[:at] + bytes([index[at] ^ 1]) + index[at + 1:], right) != [section]:
            print(f"seed index: {what} changed, and not found")
            return 1
    print(f"seed index: all {len(right[1]) // ROW} rows and the other records are what the seeds say; {len(planted)} changes found")
    return 0


if __name__ == "__main__":
    sys.exit(main())
