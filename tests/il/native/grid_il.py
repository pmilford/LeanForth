"""Every runtime word on numbers that the machine code computes in place, by value (from the Forth review of
28 December 2026, M1): the random programs of random_il.py reach these words too, but few of
their results reach an answer.

grid(FOLDER) writes g.seed, a program with one function for each word and each way that its arguments are
given (variables, a known number on either side, the same variable twice), and g.fs, which calls them with
the numbers at the edges of each type and prints what they give. It gives the numbers of functions and
calls. For test_il_native.py.
"""
import os

from random_il import BITS, EXTERNS, HEAD, NUMBERS

EDGES = sorted({*NUMBERS, 31, 32, 33, 2**32 + 5, 2**33 + 1, 2**63 + 1})
NATS = sorted({*EDGES, 2**64, 2**64 + 1, 10**30})
SMALL = {**{ty: sorted({n % 2**bits for n in EDGES}) for ty, bits in BITS.items()}, "bool": [0, 1]}
CALLS = """: number ( c-addr u -- x ) cstr-to-nat ;
: shown ( x -- ) dup scalar? if u. else dup nat-repr dup string-text type space dec dec then ;
variable xt
: function ( "name" -- ) parse-name il-find dup 0= abort" no such function" dup native-counted xt ! ;
"""


def written(kind):
    return {"nat": "tobj", "bool": "u8"}.get(kind, kind)


def cases():
    """(word, result kind, parameter kinds) of those that take and give numbers."""
    return [(name, result, given) for name, (result, given) in EXTERNS.items()
            if result != "float" and all(kind == "nat" or kind in SMALL for kind in given)]


def values(kind):
    return NATS if kind == "nat" else SMALL[kind]


def ways(given):
    """(kinds of the parameters, a known number's kind and value or None, arguments, values to call it with)."""
    first = given[0]
    if len(given) == 1:
        yield given, None, "1", [(v,) for v in values(first)]
        for v in values(first):
            yield ("nat",), (first, v), "2", [(0,)]
        return
    yield given, None, "1 2", [(a, b) for a in values(first) for b in values(given[1])]
    yield (first,), None, "1 1", [(a,) for a in values(first)]
    for v in values(given[1]):   # (both parameters of these words are of one kind)
        yield (first,), (first, v), "1 2", [(a,) for a in values(first)[::2]]
        yield (first,), (first, v), "2 1", [(a,) for a in values(first)[1::2]]


def grid(folder):
    out, calls, functions, count = [], [], 0, 0
    names = cases()
    for name, result, given in names:
        fields = " ".join(f"{i + 1} 1 {written(kind)}" for i, kind in enumerate(given))
        out.append(f"E x.{name} {written(result)} {len(given)} {fields} 1 standard all lean_{name}")
    for name, result, given in names:
        for kinds, known, arguments, runs in ways(given):
            functions += 1
            fields = " ".join(f"{i + 1} 1 {written(kind)}" for i, kind in enumerate(kinds))
            out.append(f"F G.f{functions} {written(result)} {len(kinds)} {fields}")
            if known:
                out.append(f"V 2 {written(known[0])} num {known[1]}")
            out += [f"V 9 {written(result)} fap x.{name} {len(given)} {arguments}", "R 9"]
            calls.append(f"cr .( {name} {arguments} {known[1] if known else ''} ) function G.f{functions}")
            for run in runs:
                given_now = " ".join(f's" {v}" number' if kind == "nat" else f"${v:X}" for kind, v in zip(kinds, run))
                calls.append(f"{given_now} xt @ execute " + ("shown" if result == "nat" else "u."))
                count += 1
    seed = os.path.join(folder, "g.seed")
    with open(seed, "w", encoding="ascii") as file:
        file.write("\n".join([HEAD, "M G 0", *out, f"end 1 {functions} {len(names)}"]) + "\n")
    with open(os.path.join(folder, "g.fs"), "w", encoding="ascii") as file:
        file.write(f's" {seed}" program\n' + CALLS + "\n".join(calls) + "\ncr natives\n")
    return functions, count
