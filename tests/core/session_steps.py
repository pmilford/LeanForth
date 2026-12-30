"""Writes the hand-made steps of the kernel session's tests: tests/core/session/*.ndjson.

    python3 tests/core/session_steps.py          write the files of this list
    python3 tests/core/session_steps.py --check  fail when one differs

Each file is one step of tests/core/env-session.fs's session over
tests/cli/inductive.ndjson (Two, its constructors and recursor): one
declaration, or one inductive block, as an export of its own. They are the
attacks of the kernel review of 2026-12-21 and their variants: proofs that
are right on their own branch and prove False together. Test-only.
"""
import json
import pathlib
import sys

FOLDER = pathlib.Path(__file__).parent / "session"
META = json.loads((FOLDER / "one.ndjson").read_text().splitlines()[0])


class Step:
    """An export being written: names, levels and expressions numbered as used."""

    def __init__(self):
        self.lines, self.names, self.levels, self.exprs = [META], {"": 0}, {0: 0}, {}

    def put(self, table, key, record, index):
        table[key] = len(table)
        self.lines.append({index: table[key], **record})
        return table[key]

    def name(self, text):
        if text in self.names:
            return self.names[text]
        prefix, _, last = text.rpartition(".")
        return self.put(self.names, text, {"str": {"pre": self.name(prefix), "str": last}}, "in")

    def level(self, level):
        if level in self.levels:
            return self.levels[level]
        record = {"succ": self.level(level - 1)} if isinstance(level, int) else {"param": self.name(level)}
        return self.put(self.levels, level, record, "il")

    def expr(self, e):
        if e in self.exprs:
            return self.exprs[e]
        kind = e[0]
        if kind == "bvar":
            record = {"bvar": e[1]}
        elif kind == "sort":
            record = {"sort": self.level(e[1])}
        elif kind == "const":
            record = {"const": {"name": self.name(e[1]), "us": [self.level(u) for u in e[2]]}}
        elif kind == "app":
            fn, arg = self.expr(e[1]), self.expr(e[2])
            record = {"app": {"arg": arg, "fn": fn}}
        elif kind == "mdata":
            record = {"mdata": {"data": {"note": "Lean.DataValue.ofBool true"}, "expr": self.expr(e[1])}}
        else:
            domain, body = self.expr(e[1]), self.expr(e[2])
            record = {kind: {"binderInfo": "default", "body": body, "name": self.name("x"), "type": domain}}
        return self.put(self.exprs, e, record, "ie")

    def value(self, kind, name, type_, value, params=(), **relaxed):
        n, t, v = self.name(name), self.expr(type_), self.expr(value)
        body = {"all": [n], "levelParams": [self.name(p) for p in params], "name": n, "type": t, "value": v}
        if kind == "def":
            body |= {"hints": {"regular": 1}, "safety": "safe"}
        self.lines.append({kind: body | relaxed})

    def block(self, name, sort, constructors, unsafe=False):
        """An inductive type without its recursor; constructors have no fields."""
        n, t = self.name(name), self.expr(sort)
        ctors = [{"cidx": i, "induct": n, "isUnsafe": unsafe, "levelParams": [], "name": self.name(c),
                  "numFields": 0, "numParams": 0, "type": self.expr(const(name))}
                 for i, c in enumerate(constructors)]
        type_ = {"all": [n], "ctors": [c["name"] for c in ctors], "isRec": False, "isReflexive": False,
                 "isUnsafe": False, "levelParams": [], "name": n, "numIndices": 0, "numNested": 0,
                 "numParams": 0, "type": t}
        self.lines.append({"inductive": {"ctors": ctors, "recs": [], "types": [type_]}})

    def text(self):
        return "".join(json.dumps(line, separators=(",", ":"), sort_keys=True) + "\n" for line in self.lines)


def const(name, *levels):
    return ("const", name, levels)


def app(fn, *args):
    for arg in args:
        fn = ("app", fn, arg)
    return fn


def lam(domain, body):
    return ("lam", domain, body)


def pi(domain, body):
    return ("forallE", domain, body)


def bvar(i):
    return ("bvar", i)


PROP, TYPE = ("sort", 0), ("sort", 1)
FALSE = pi(PROP, bvar(0))                  # forall p : Prop, p
TRUE = pi(PROP, pi(bvar(0), bvar(1)))      # forall p : Prop, p -> p
TWO, FIRST, SECOND = const("Two"), const("Two.first"), const("Two.second")
STEPS = {}


def one(file, *declaration, **fields):
    step = Step()
    step.value(*declaration, **fields)
    STEPS[file] = step.text()


def relaxed(file, safety, *members, alone=False):
    """A step of declarations for Lean's relaxed check (ADR 0023): (name, type, value) each."""
    step = Step()
    for i, (name, type_, value) in enumerate(members):
        group = "alone" if alone else "last" if i + 1 == len(members) else "more"
        step.value("def", name, type_, value, safety=safety, group=group)
    STEPS[file] = step.text()


def block(file, *declaration, **options):
    step = Step()
    step.block(*declaration, **options)
    STEPS[file] = step.text()


# A: P is True of Two.first and False of Two.second; c is the one on a branch, the other on another.
def clash(prefix, c):
    at_c = app(const("P"), const(c))
    one(prefix + "true", "thm", "d1", at_c, lam(PROP, lam(bvar(0), bvar(0))))
    one(prefix + "false", "thm", "d2", pi(at_c, FALSE), lam(at_c, bvar(0)))
    one(prefix + "same", "thm", "d3", pi(at_c, at_c), lam(at_c, bvar(0)))


one("P", "def", "P", pi(TWO, PROP),
    lam(TWO, app(const("Two.rec", 1), lam(TWO, PROP), TRUE, FALSE, bvar(0))))
clash("c-", "c")
one("k1", "def", "Two.k", TWO, FIRST)          # the clash in a name under a base name
one("k2", "def", "Two.k", TWO, SECOND)
clash("k-", "Two.k")
one("false", "thm", "bad", FALSE, app(const("d2"), const("d1")))
one("false3", "thm", "bad3", FALSE, app(const("d2"), app(const("d3"), const("d1"))))
one("only-true", "thm", "good", app(const("P"), const("c")), const("d1"))   # the right twin

# A': the clash behind a definition: the proofs never name c.
one("Q", "def", "Q", PROP, app(const("P"), const("c")))
one("q-true", "thm", "d1", const("Q"), lam(PROP, lam(bvar(0), bvar(0))))
one("q-false", "thm", "d2", pi(const("Q"), FALSE), lam(const("Q"), bvar(0)))

# B: the clash in an inductive block: E has no constructor on one branch, E.e on another.
block("E0", "E", TYPE, [])
block("E1", "E", TYPE, ["E.e"])
one("e-none", "thm", "d2", pi(const("E"), FALSE),
    lam(const("E"), app(const("E.rec", 0), lam(const("E"), FALSE), bvar(0))))
one("e-some", "def", "d1", const("E"), const("E.e"))
one("e-def", "def", "E.e", TWO, FIRST)         # a constructor's name taken by a definition
one("e-rec", "def", "E.rec", TWO, FIRST)       # the generated recursor's

# Outcomes: a type found only by whnf has no recipe for its recursor (unknown); a safe type with
# an unsafe constructor is unsupported.
one("S", "def", "S", ("sort", 2), TYPE)
block("W", "W", const("S"), ["W.mk"])
one("use-W", "def", "useW", TWO,
    app(const("W.rec", 1), lam(const("W"), TWO), FIRST, const("W.mk")))
one("false-W", "thm", "badW", FALSE,
    app(const("W.rec", 0), lam(const("W"), FALSE), lam(PROP, bvar(0)), const("W.mk")))
block("mixed", "Mx", TYPE, ["Mx.mk"], unsafe=True)

# Over the base one.ndjson, whose type One leaves its recursor out: Lean's kernel made One.rec.
one("use-One-rec", "def", "r", const("One"),
    app(const("One.rec", 1), lam(const("One"), const("One")), const("One.mk"), const("One.mk")))
one("no-One-rec", "def", "r", const("One"), const("One.recs"))

# A step with a universe parameter no step had, and terms copied above an mdata record.
SORT_W = ("sort", "w")
one("mdata-app", "def", "ma", pi(SORT_W, SORT_W),
    lam(SORT_W, app(lam(SORT_W, bvar(0)), ("mdata", bvar(0)))), ["w"])
one("mdata-binder", "def", "mb", pi(SORT_W, SORT_W), lam(SORT_W, ("mdata", bvar(0))), ["w"])
one("mdata-wrong", "def", "mw", pi(SORT_W, SORT_W), lam(SORT_W, ("mdata", TWO)), ["w"])


# Relaxed declarations (ADR 0023; tests/core/session-relaxed.fs): the constant u, unsafe on one
# branch and safe on another, what was checked against each, and a partial group.
relaxed("un-u", "unsafe", ("u", FALSE, const("u")), alone=True)
relaxed("un-v", "unsafe", ("v", FALSE, const("u")), alone=True)
relaxed("un-wrong", "unsafe", ("bad", FALSE, FIRST), alone=True)
relaxed("pa-pq", "partial", ("p", FALSE, const("q")), ("q", FALSE, const("p")))
relaxed("pa-r", "partial", ("r", FALSE, const("q")))
relaxed("pa-half", "partial", ("p", FALSE, const("q")), ("q", FALSE, FIRST))
relaxed("un-two", "unsafe", ("w", TWO, const("u")), alone=True)
one("sa-u", "def", "u", TWO, FIRST)
one("sa-q", "def", "q", TWO, FIRST)
one("sa-p", "def", "p", TWO, FIRST)
one("sa-two", "def", "w", TWO, const("u"))
one("sa-false-u", "thm", "bad", FALSE, const("u"))
one("sa-false-q", "thm", "bad", FALSE, const("q"))
one("sa-hidden", "def", "bad", TWO, app(lam(FALSE, FIRST), const("u")))
one("sa-opaque", "opaque", "bad", FALSE, const("u"), isUnsafe=False)
# An inductive type whose own type is a relaxed definition, unsafe or partial.
relaxed("un-sort", "unsafe", ("us", ("sort", 2), TYPE), alone=True)
relaxed("pa-sort", "partial", ("ps", ("sort", 2), TYPE))
one("sa-sort", "def", "us", ("sort", 2), TYPE)
block("sa-block-un", "A", const("us"), ["A.a"])
block("sa-block-pa", "A", const("ps"), ["A.a"])

# An unsafe inductive block: UK : Prop | mk : (UK -> UK) -> UK, whose field no safe block may have,
# with the recursor that Lean's kernel makes of it; and safe steps that use it.
UK, UMK = const("UK"), const("UK.mk")
TO_UK, MOTIVE = pi(UK, UK), pi(UK, ("sort", "u"))
MINOR = pi(TO_UK, pi(pi(UK, app(bvar(2), app(bvar(1), bvar(0)))), app(bvar(2), app(UMK, bvar(1)))))


def unsafe_block(file, rhs):
    step = Step()
    n, mk, rec = step.name("UK"), step.name("UK.mk"), step.name("UK.rec")
    ctor = {"cidx": 0, "induct": n, "isUnsafe": True, "levelParams": [], "name": mk, "numFields": 1,
            "numParams": 0, "type": step.expr(pi(TO_UK, UK))}
    recursor = {"all": [n], "isUnsafe": True, "k": False, "levelParams": [step.name("u")], "name": rec, "numIndices": 0,
                "numMinors": 1, "numMotives": 1, "numParams": 0,
                "rules": [{"ctor": mk, "nfields": 1, "rhs": step.expr(rhs)}],
                "type": step.expr(pi(MOTIVE, pi(MINOR, pi(UK, app(bvar(2), bvar(0))))))}
    type_ = {"all": [n], "ctors": [mk], "isRec": True, "isReflexive": True, "isUnsafe": True, "levelParams": [],
             "name": n, "numIndices": 0, "numNested": 0, "numParams": 0, "type": step.expr(PROP)}
    step.lines.append({"inductive": {"ctors": [ctor], "group": "alone", "recs": [recursor], "types": [type_]}})
    STEPS[file] = step.text()


HYPOTHESIS = lam(UK, app(const("UK.rec", "u"), bvar(3), bvar(2), app(bvar(1), bvar(0))))
unsafe_block("un-block", lam(MOTIVE, lam(MINOR, lam(TO_UK, app(bvar(1), bvar(0), HYPOTHESIS)))))
unsafe_block("un-block-wrong", lam(MOTIVE, lam(MINOR, lam(TO_UK, app(bvar(1), bvar(0), bvar(0))))))
relaxed("un-of-block", "unsafe", ("uk", UK, app(UMK, lam(UK, bvar(0)))), alone=True)
one("sa-of-block", "def", "sk", PROP, UK)
one("sa-of-mk", "thm", "sm", pi(TO_UK, UK), UMK)
one("sa-UK", "def", "UK", PROP, FALSE)


def main(arguments):
    stale = []
    for name, text in STEPS.items():
        path = FOLDER / (name + ".ndjson")
        if arguments == ["--check"]:
            if not path.exists() or path.read_text() != text:
                stale.append(path.name)
        else:
            path.write_text(text)
    if stale:
        sys.exit("session_steps.py: write again: " + " ".join(stale))


if __name__ == "__main__":
    main(sys.argv[1:])
