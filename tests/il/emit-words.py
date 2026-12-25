#!/usr/bin/env python3
"""What the emitter compiles into Lean's words, checked from its source (a unit test).

  python3 tests/il/emit-words.py

Compiled Lean code may call only runtime words (lf-rt), Lean's own compiled words, the
frame's primitives and a few control and stack words (src/il/RUNTIME_WORDS.md, "Besides
runtime words"). The emitter, src/il/emit.fs, and the frame, src/il/frame.fs, compile code
in three ways, and this test reads each from their source:

- POSTPONE NAME: NAME must be one of the glue words listed below;
- COMPILE, : only in rt, (a runtime word) and call, (a declaration's word or extern);
- a runtime word by its name (`s" NAME" rt,`, the prefixes of typed-rt, and apply-N, the
  names of a table): every such name must be in emit.fs's table rt-used, which emit-new
  makes ready, and every name of rt-used must be in RUNTIME_WORDS.md.

Exit 0 when all hold, 1 with each finding.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
EMIT = ROOT / "src/il/emit.fs"
FRAME = ROOT / "src/il/frame.fs"
DOC = ROOT / "src/il/RUNTIME_WORDS.md"

GLUE = {"if", "else", "then", "ahead", "begin", "again", "exit", ";", "cs-pick", "cs-roll",
        "literal", "sliteral", "dup", "drop", "over", "=", "0=", "@", "xor", "failed-call",
        # a closed term's read, computed at its first (part P3b, review tr-p3a M3)
        "lazy@",
        # the read of a constant whose body is not compiled yet (src/il/stubs.fs)
        "constant-value",
        # the frame's primitives on Gforth 1.0 and 0.7.3
        ">l", "@localn", "!localn", "lp+!", "@local#", "laddr#", "lp+!#", "!",
        # leaves compiling after a THROW in a body (abandon): no code
        "["}
COMPILERS = {"rt,", "call,"}
TYPE_SUFFIXES = ["float", "uint8", "uint16", "uint32", "uint64", "usize", "float32"]
# box and unbox take a type's own word only for these (emit.fs's own-boxes)
OWN_BOXES = ["usize", "uint32", "uint64", "float", "float32"]
# the scalar fields ctor-get-T and ctor-set-T read and write (emit.fs's field-types)
FIELD_TYPES = ["float", "uint8", "uint16", "uint32", "uint64", "float32"]
MASKS = {"field-types": FIELD_TYPES, "own-boxes": OWN_BOXES}


def code(text):
    """The source without comments and strings other than s" names."""
    text = re.sub(r"\\ .*", "", text)
    return re.sub(r"\( [^)]*\)", "", text)


def definitions(text):
    """(name, body) of each colon definition."""
    return re.findall(r"(?m)^:\s+(\S+)(.*?)(?=^:\s|\Z)", text, flags=re.S)


def main():
    emit, frame = code(EMIT.read_text()), code(FRAME.read_text())
    findings = []
    for name, text in (("emit.fs", emit), ("frame.fs", frame)):
        for word in re.findall(r"(?i)postpone\s+(\S+)", text):
            if word.lower() not in GLUE:
                findings.append(f"{name}: postpone {word} is not a glue word")
    for name, body in definitions(emit):
        if "compile," in body.split() and name not in COMPILERS:
            findings.append(f"emit.fs: {name} uses compile, (only rt, and call, may)")
    table = re.search(r"create rt-used(.*?)0 c, align", emit, flags=re.S)
    used = set(re.findall(r's" (\S+)" counted,', table.group(1))) if table else set()
    if not used:
        findings.append("emit.fs: no table rt-used")
    # rt-need-all also names each prefix with the types of a mask, and apply-1 .. apply-16
    for prefix, mask in re.findall(r's" ([a-z-]+-)" (\S+) typed-need', emit):
        used |= {prefix + suffix for suffix in MASKS.get(mask, [])}
    if "apply-need" in emit:
        used |= {f"apply-{n}" for n in range(1, 17)}
    named = set(re.findall(r's" ([a-z0-9?-]+)" rt,', emit))
    for prefix in re.findall(r's" ([a-z-]+-)" (?:\S+ )*typed-rt,', emit):
        suffixes = OWN_BOXES if prefix in ("box-", "unbox-") else TYPE_SUFFIXES
        named |= {prefix + suffix for suffix in suffixes}
    named |= {f"apply-{n}" for n in range(1, 17)}
    inc = re.search(r"create inc-names(.*?)0 c, align", emit, flags=re.S)
    named |= set(re.findall(r's" (\S+)" counted,', inc.group(1))) if inc else set()
    for word in sorted(named - used):
        findings.append(f"emit.fs: {word} is compiled but not in rt-used")
    doc = DOC.read_text()
    for word in sorted(used):
        if f"`{word}`" not in doc and not re.search(rf"`{re.escape(word.rsplit('-', 1)[0])}-T`", doc) \
                and not (word.startswith("apply-") and "`apply-1` .. `apply-16`" in doc):
            findings.append(f"RUNTIME_WORDS.md: {word} of rt-used is not listed")
    for f in findings:
        print(f)
    print(f"emit-words: {len(used)} runtime words in rt-used, {len(findings)} findings")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
