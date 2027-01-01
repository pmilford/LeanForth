#!/usr/bin/env python3
"""Report style metrics for LeanForth's Forth source. Read-only; never fails.

Usage: python3 scripts/forth-metrics.py [--words N] [PATH ...]
Default paths: src/. Prints, per file and in total:
  - colon definitions, macro: ones too, and their length in source lines (1-2, 3-5, 6-10, >10)
  - definitions without a stack comment `( ... -- ... )` right after the name
  - globals: VARIABLE, 2VARIABLE, VALUE, CREATE, BUFFER:, and every top-level
    use of a project defining word (a colon definition whose body uses
    CREATE, such as store: or walk:), since each use creates mutable state.
    Context members (context-record:, context-store:, context-walk:,
    context-walk2:, context-frames:; src/lib/context.fs) are state too, but
    one copy per checker context, and are counted separately as members.
    CONSTANTs are counted separately; structure words define layouts, not
    state, and are not counted. A word that the word before it reads as a
    name is not counted either, such as the JSON key after nd-member in
    `0 let-value ' v-expr nd-member value`: the words that read one are
    the defining and parsing words above, ' ['] POSTPONE CHAR [CHAR]
    [DEFINED] [UNDEFINED], and every colon definition that uses CREATE,
    PARSE-NAME, PARSE or WORD, directly or through another such word
  - definitions of more than 25 tokens (TOKEN_LIMIT): the body without comments, a string or the name of a
    local one token each
  - definitions with locals (`{: ... :}`, Gforth's `{ ... }`, `LOCALS|`), those of them without a comment
    `\\ locals: REASON` at the word (in it, or in the comment block right above it; locals: begins the comment, and
    the reason has at least three words), and the forms that
    docs/development/FORTH_STYLE.md, section 4, rules out (RULED_OUT)
  - deep stack shuffling (ROT -ROT PICK ROLL 2SWAP 2OVER 2ROT) and
    return-stack use (>R R> R@ 2>R 2R> 2R@)
  - source lines longer than 90 characters, which make the line-based
    length buckets look better than the code is
With --words N, also lists the N longest definitions.

These are review signals for docs/development/FORTH_REVIEWER.md, not proofs
of quality: a long word can be the clearest choice, and a short one can hide
a bad stack contract.
"""
import itertools
import pathlib
import re
import sys
from collections import Counter

GLOBALS = {"variable", "2variable", "value", "2value", "create", "buffer:", "fvariable"}
CONSTANTS = {"constant", "2constant"}
SHUFFLES = {"rot", "-rot", "pick", "roll", "2swap", "2over", "2rot"}
RSTACK = {">r", "r>", "r@", "2>r", "2r>", "2r@"}
STRING_WORDS = {'."', 's"', 'c"', 'abort"', '.(', 's\\"'}
# Defining words that create layouts or constants, not mutable state.
NOT_STATE = {"begin-structure", "end-structure", "+field", "field:", "cfield:"}
# Defining words that declare per-context state (src/lib/context.fs).
MEMBERS = {"context-record:", "context-store:", "context-walk:", "context-walk2:",
           "context-frames:"}
# Standard words that read the next word of the source as a name.
NAMING = {"'", "[']", "postpone", "char", "[char]", "[defined]", "[undefined]"}
# Words whose use in a colon definition makes it read a name too.
READERS = {"create", "parse-name", "parse", "word"}
# Words that read the next word of the source as text: [char] (also inside
# a colon definition, where it runs at once), CHAR and the project's
# lfa-natural! (author/groups.fs), and lfa-naturals (author/words.fs) and
# form: (a converter row, convert/convert.fs: a kind and its texts) the
# rest of its line, these outside a definition only (inside one they are
# compiled and read nothing then). That text is no comment, string or
# definition start ([char] \ is a character, lfa-natural! : a
# reservation), so it is yielded as PLAIN + the text, one word that matches
# no keyword.
NEXT_TEXT = {"[char]"}
NEXT_TEXT_OUTSIDE = {"char", "lfa-natural!"}
LINE_TEXT_OUTSIDE = {"lfa-naturals", "form:"}
PLAIN = "\x00"
TOKEN_LIMIT = 25
LOCALS = {"{:": ":}", "{": "}", "locals|": "|"}
REASON = re.compile(r"(?:^|\s)(\\|\()\s+locals:\s+(.*)", re.I)
REASON_WORDS = 3
# Words that open and close a stretch that runs not always or not once; WHILE, ELSE and ENDOF keep the depth.
OPENS = {"if", "begin", "ahead", "case", "of", "?of", "do", "?do", "+do", "-do", "u+do", "u-do", "?dup-if", "?dup-0=-if"}
CLOSES = {"then", "endif", "until", "again", "repeat", "loop", "+loop", "-loop", "endcase", "endof"}
RETURN_CELLS = {">r": 1, "2>r": 2, "r>": -1, "rdrop": -1, "2r>": -2, "2rdrop": -2}
# The forms of locals that section 4 of the style guide rules out.
SECOND, INSIDE, AFTER_R, AT_ONCE = ("a second list of locals", "a list inside IF or a loop", "a list after >R",
                                    "locals pushed back in the same order at once")
RULED_OUT = (SECOND, INSIDE, AFTER_R, AT_ONCE)
# The words that open a definition, each with the word that ends it (macro: is src/lib/macro.fs's,
# rt-macro: src/rt/words.fs's).
ENDS = {":": ";", ":noname": ";", "macro:": ";macro", "rt-macro:": ";macro"}


def tokens(text):
    """Yield (line, token) with comments and string bodies removed.

    Paren comments are yielded as the single token "(comment)" so the caller
    can see a stack comment's position.
    """
    inside = False   # within a colon definition
    for number, line in enumerate(text.splitlines(), 1):
        i, n, text_next, text_line = 0, len(line), False, False
        while i < n:
            while i < n and line[i].isspace():
                i += 1
            if i >= n:
                break
            j = i
            while j < n and not line[j].isspace():
                j += 1
            word = line[i:j]
            low = word.lower()
            if text_next or text_line:
                text_next = False
                yield number, PLAIN + low
                i = j
                continue
            text_next = low in NEXT_TEXT or (not inside and low in NEXT_TEXT_OUTSIDE)
            text_line = not inside and low in LINE_TEXT_OUTSIDE
            if low in ENDS or low in ENDS.values():
                inside = low in ENDS
            if low == "\\":
                break
            if low == "(":
                close = line.find(")", j)
                yield number, "(comment)"
                i = n if close < 0 else close + 1
                continue
            if low in STRING_WORDS:
                close = line.find(")" if low == ".(" else '"', j + 1)
                yield number, low
                i = n if close < 0 else close + 1
                continue
            yield number, low
            i = j


def bodies(paths):
    """The words of each colon definition's body, by name, leaving out the
    structure words."""
    found = {}
    for path in paths:
        toks = [t for _, t in tokens(path.read_text(encoding="utf-8", errors="replace"))]
        for k, tok in enumerate(toks[:-1]):
            if tok in ENDS and tok != ":noname" and (k == 0 or toks[k - 1] != ":"):   # not such a word's own name
                end = toks.index(ENDS[tok], k) if ENDS[tok] in toks[k:] else len(toks)
                if toks[k + 1] not in NOT_STATE:
                    found[toks[k + 1]] = set(toks[k + 2:end])
    return found


def users(bodies, seeds):
    """Names whose body uses one of seeds, directly or through another such
    name."""
    found, grown = set(), True
    while grown:
        new = {name for name, body in bodies.items()
               if name not in found and (body & seeds or body & found)}
        found |= new
        grown = bool(new)
    return found


def definers(paths):
    """Names of colon definitions whose body uses CREATE, directly or through
    another defining word (such as walk2: through walk-sized)."""
    return users(bodies(paths), {"create"}) - MEMBERS


def namers(paths):
    """Every word that reads the next word of the source as a name."""
    return (users(bodies(paths), READERS) | NAMING | GLOBALS | CONSTANTS | MEMBERS
            | NOT_STATE - {"end-structure"})


def analyse(path, defining=frozenset(), naming=frozenset()):
    return analyse_text(path.read_text(encoding="utf-8", errors="replace"), defining, naming)


def analyse_text(text, defining=frozenset(), naming=frozenset()):
    toks, lines = list(tokens(text)), text.splitlines()
    defs, stats = [], Counter()
    stats["long lines"] = sum(len(line) > 90 for line in lines)
    k, named = 0, False
    while k < len(toks):
        line, tok = toks[k]
        if named:                # a name the word before reads, not a use
            named = False
            k += 1
            continue
        if tok in MEMBERS:
            stats["members"] += 1
            stats["member:" + tok] += 1
        elif tok in GLOBALS or tok in defining:
            stats["globals"] += 1
            stats["global:" + tok] += 1
        elif tok in CONSTANTS:
            stats["constants"] += 1
        named = tok in naming or tok in defining
        if tok in ENDS:
            named_one = tok != ":noname"
            name = toks[k + 1][1] if named_one and k + 1 < len(toks) else ":noname"
            body_start = k + (2 if named_one else 1)
            has_comment = body_start < len(toks) and toks[body_start][1] == "(comment)"
            end = body_start
            while end < len(toks) and toks[end][1] != ENDS[tok]:
                end += 1
            body = [t for _, t in toks[body_start:end]]
            last = toks[end][0] if end < len(toks) else toks[-1][0]
            locals_used = any(t in LOCALS for t in plain_body(body))
            defs.append({
                "name": name, "line": line, "lines": last - line + 1,
                "words": sum(1 for t in body if t != "(comment)"),
                "comment": has_comment, "locals": locals_used, "body": body,
                "reason": locals_used and reasoned(lines, line, last), "ruled out": ruled_out(body),
                "shuffles": sum(t in SHUFFLES for t in body),
                "rstack": sum(t in RSTACK for t in body),
            })
            k, named = end + 1, False   # MACRO: reads a name too: its own, read above
            continue
        k += 1
    return defs, stats


def plain_body(body):
    """The tokens of a body without its comments and without the words that POSTPONE only compiles."""
    return [t for k, t in enumerate(body) if t != "(comment)" and (k == 0 or body[k - 1] != "postpone")]


def initialised(names):
    """The locals of a list that take their value from the stack: not those after |, no result after --, no type (W: D:)."""
    for stop in ("|", "--"):
        names = names[:names.index(stop)] if stop in names else names
    return [n for n in names if not re.fullmatch(r"(?:w|d|c|f|xt|[wdcf]a)\^?:|[wdcf]\^", n)]


def ruled_out(body):
    """Which of RULED_OUT a definition's body (its tokens) does, in that order. A quotation counts as a word of its own."""
    body, found = plain_body(body), set()
    frames, k = [[0, 0, 0]], 0      # of each open quotation: lists, control structures open, cells on the return stack
    while k < len(body):
        tok, frame = body[k], frames[-1]
        if tok == "[:":
            frames.append([0, 0, 0])
        elif tok == ";]" and len(frames) > 1:
            frames.pop()
        elif tok in LOCALS and LOCALS[tok] in body[k + 1:]:
            end = body.index(LOCALS[tok], k + 1)
            names = initialised(body[k + 1:end])
            found |= {kind for kind, so in ((SECOND, frame[0]), (INSIDE, frame[1]), (AFTER_R, frame[2]),
                                            (AT_ONCE, names and body[end + 1:end + 1 + len(names)] == names)) if so}
            frame[0] += 1
            k = end
        elif tok in OPENS or tok in CLOSES:
            frame[1] = max(0, frame[1] + (1 if tok in OPENS else -1))
        elif tok in RETURN_CELLS:
            frame[2] = max(0, frame[2] + RETURN_CELLS[tok])
        k += 1
    return [kind for kind in RULED_OUT if kind in found]


def reasoned(lines, first, last):
    """Whether the definition on the lines FIRST to LAST (from 1) says `locals: REASON`, in it or in the comment above it."""
    above = first - 1
    while above > 0 and lines[above - 1].lstrip().startswith("\\"):
        above -= 1
    for k in range(above, last):
        said = REASON.search(lines[k])
        if said and said[1] == "(":
            reason = said[2].split(")")[0]
        elif said:
            more = itertools.takewhile(lambda line: line.lstrip().startswith("\\"), lines[k + 1:last])
            reason = " ".join([said[2], *(line.lstrip()[1:] for line in more)])
        if said and len(re.findall(r"\w+", reason)) >= REASON_WORDS:
            return True
    return False


def bucket(lines):
    return "1-2" if lines <= 2 else "3-5" if lines <= 5 else "6-10" if lines <= 10 else ">10"


def summarise(label, defs, stats):
    sizes = Counter(bucket(d["lines"]) for d in defs)
    total = len(defs) or 1
    share = lambda key: f"{sizes[key]} ({100 * sizes[key] // total}%)"
    return (f"{label}: {len(defs)} words; lines 1-2 {share('1-2')}, 3-5 {share('3-5')}, "
            f"6-10 {share('6-10')}, >10 {share('>10')}; "
            f"no stack comment {sum(not d['comment'] for d in defs)}; "
            f"globals {stats['globals']}, context members {stats['members']}, "
            f"constants {stats['constants']}; "
            f"over {TOKEN_LIMIT} tokens {sum(d['words'] > TOKEN_LIMIT for d in defs)}; "
            f"locals {sum(d['locals'] for d in defs)}, without a reason "
            f"{sum(d['locals'] and not d['reason'] for d in defs)}, in a form ruled out {sum(bool(d['ruled out']) for d in defs)}; "
            f"deep shuffles {sum(d['shuffles'] for d in defs)}; "
            f"return-stack ops {sum(d['rstack'] for d in defs)}; "
            f"lines over 90 chars {stats['long lines']}")


def main(argv):
    longest = 0
    if "--words" in argv:
        index = argv.index("--words")
        longest = int(argv[index + 1])
        argv = argv[:index] + argv[index + 2:]
    roots = [pathlib.Path(p) for p in (argv or ["src"])]
    files = sorted(f for r in roots for f in ([r] if r.is_file() else r.rglob("*.fs")))
    all_defs, all_stats = [], Counter()
    by_dir = {}
    # Defining words are found in all of src/, whichever files are reported.
    project = sorted(pathlib.Path(__file__).resolve().parent.parent.glob("src/**/*.fs"))
    defining, naming = definers(files + project), namers(files + project)
    for path in files:
        defs, stats = analyse(path, defining, naming)
        print(summarise(str(path), defs, stats))
        all_defs += [dict(d, file=str(path)) for d in defs]
        all_stats.update(stats)
        group = by_dir.setdefault(str(path.parent), [[], Counter(), 0])
        group[0].extend(defs)
        group[1].update(stats)
        group[2] += 1
    if len(by_dir) > 1:
        print()
        for folder, (defs, stats, count) in sorted(by_dir.items()):
            print(summarise(f"{folder}/ ({count} files)", defs, stats))
    print()
    print(summarise(f"TOTAL ({len(files)} files)", all_defs, all_stats))
    kinds = sorted((k[7:], v) for k, v in all_stats.items() if k.startswith("global:"))
    print("Globals by kind: " + ", ".join(f"{k.upper()} {v}" for k, v in kinds))
    members = sorted((k[7:], v) for k, v in all_stats.items() if k.startswith("member:"))
    print("Context members by kind: " + ", ".join(f"{k.upper()} {v}" for k, v in members))
    if longest:
        print(f"\nLongest {longest} definitions (source lines, words):")
        for d in sorted(all_defs, key=lambda d: -d["lines"])[:longest]:
            print(f"  {d['lines']:3d} lines {d['words']:4d} words  {d['file']}:{d['line']}  {d['name']}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
