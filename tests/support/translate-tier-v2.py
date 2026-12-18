#!/usr/bin/env python3
"""Translate snapshot fixtures from tier format 1 to tier format 2 (ADR 0022).

Test support, run once on 2026-12-17 over tests/snapshots/v7, v8 and v9:
python3 tests/support/translate-tier-v2.py tests/snapshots/v*/*.lfsnap

Tier format 2 keeps each expression's and level's data word in Lean's
Expr.Data layout (src/core/expr-data.fs): the depth in bits 0-7 (saturating
at 255), the free-variable bit 8, the parameter bit 11, the loose range in
bits 12-31. Format 1 kept the range in bits 0-19, the parameter bit 20, the
free-variable bit 21 and the depth in bits 22-31 (at most 1023). A level's
word held its parameter bit alone. Nothing else in a snapshot holds a data
word. The translation rewrites the words of the levels (tier section 3) and
of the expressions (section 7), sets the tier's version (section 0, field 0)
to 2, and computes again every changed section's SHA-256 in the table and the
header's (src/lib/sections.fs). A layer names its base by the base's header
SHA-256 (kernel/env-snapshot.fs, header fields 8-15), so a layer whose base
is translated in the same run gets the base's new one, and its header is
sealed again. The loader recomputes every data word from
the children and refuses a file whose words differ, and the tests compare
fixture set v9 with a fresh save, so a wrong translation fails them.
"""
import hashlib
import sys
from pathlib import Path

TABLE, SLOT, HEAD_SUM = 96, 64, 4064
LAYERS, BASE = 24 + 4 * 7, 24 + 4 * 8   # header fields 7 (layers) and 8-15 (the base)
TIER_INFO, TIER_LEVELS, TIER_EXPRS = 0, 3, 7


def u32(data, at):
    return int.from_bytes(data[at:at + 4], "little")


def put32(data, at, value):
    data[at:at + 4] = value.to_bytes(4, "little")


def slot(data, i):
    base = TABLE + SLOT * i
    offset = int.from_bytes(data[base + 16:base + 24], "little")
    length = int.from_bytes(data[base + 24:base + 32], "little")
    return base, offset, length


def expr_word(old):
    depth = min(old >> 22, 255)
    fvar = (old >> 21) & 1
    param = (old >> 20) & 1
    return depth | fvar << 8 | param << 11 | (old & 0xFFFFF) << 12


def level_word(old):
    return 0x800 if old & (1 << 20) else 0


def rewrite(data, section, word):
    _, offset, length = slot(data, section)
    for at in range(offset + 12, offset + length, 16):
        put32(data, at, word(u32(data, at)))


def reseal(data, section):
    base, offset, length = slot(data, section)
    data[base + 32:base + 64] = hashlib.sha256(data[offset:offset + length]).digest()


def seal(data):
    data[HEAD_SUM:HEAD_SUM + 32] = hashlib.sha256(data[:HEAD_SUM]).digest()


def translate(path, renamed):
    data = bytearray(Path(path).read_bytes())
    old = bytes(data[HEAD_SUM:HEAD_SUM + 32])
    _, info, _ = slot(data, TIER_INFO)
    if u32(data, info) != 1:
        raise SystemExit(f"{path}: tier version {u32(data, info)}, not 1")
    put32(data, info, 2)
    rewrite(data, TIER_LEVELS, level_word)
    rewrite(data, TIER_EXPRS, expr_word)
    for section in (TIER_INFO, TIER_LEVELS, TIER_EXPRS):
        reseal(data, section)
    seal(data)
    renamed[old] = bytes(data[HEAD_SUM:HEAD_SUM + 32])
    return data


def rebase(data, renamed):
    base = bytes(data[BASE:BASE + 32])
    if u32(data, LAYERS) == 1 and base in renamed:
        data[BASE:BASE + 32] = renamed[base]
        seal(data)


if __name__ == "__main__":
    renamed = {}
    files = {name: translate(name, renamed) for name in sys.argv[1:]}
    for name, data in files.items():
        rebase(data, renamed)
        Path(name).write_bytes(data)
        print(hashlib.sha256(data).hexdigest(), name)
