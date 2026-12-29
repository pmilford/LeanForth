"""Random programs in Lean's intermediate language, as a seed file (docs/development/SEED.md).

Program(seed).text(FUNCTIONS) gives the seed's text; its functions R.run0, R.run1 .. take one object
that they do not use and give a tree. For test_il_native.py. Every program is well typed and counts its
references right: each function says which of its parameters it owns; what a statement takes over is
handed on or first counted up, and what is left at the end of a way is let go.

A tree is an object of these constructors:
  0 leaf   no field: a boxed number      1 node, 6 pair   two trees
  2 row    a tree; a usize, and u64, u32, u16 and u8 bytes
  3 nat    a natural number              4 fun   a closure of one tree      5 text  a string
"""
import random

HEAD = "lfseed 2 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc random"
SHAPES = {0: (), 1: ("tree", "tree"), 2: ("tree",), 3: ("nat",), 4: (("fun", 1, "tree"),), 5: ("text",),
          6: ("tree", "tree")}
SCALARS = ("u8", "u16", "u32", "u64", "usize")
BITS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64}
CNAMES = {"u8": "uint8", "u16": "uint16", "u32": "uint32", "u64": "uint64", "usize": "usize"}
ROW = (("u64", 0), ("u32", 8), ("u16", 12), ("u8", 14))   # the scalar fields of a row
NUMBERS = (0, 1, 2, 3, 7, 8, 63, 64, 127, 128, 255, 256, 65535, 65536, 2**31 - 1, 2**31, 2**32 - 1, 2**32,
           2**62 - 1, 2**62, 2**63 - 1, 2**63, 2**64 - 1)
NATS = NUMBERS + (5, 10, 2**63 - 2, 2**64, 10**30)


def info(tag):
    fields = len(SHAPES[tag])
    return f"T.c{tag} {tag} {fields} " + ("1 16" if tag == 2 else "0 0")


def ctype(kind):
    """The type that Lean writes for a value of this kind."""
    if kind in SCALARS or kind == "float":
        return kind
    if kind == "bool":
        return "u8"
    return "tobj" if kind in ("tree", "nat", "token", "box", 0) else "obj"


def externs():
    """{name: (C name, result kind, parameter kinds)}; all of them borrow their objects."""
    found = {}
    for ty in SCALARS:
        c = CNAMES[ty]
        for op in ("add", "sub", "mul", "land", "lor", "xor", "shift_left", "shift_right"):
            found[f"{c}_{op}"] = (ty, (ty, ty))
        for op in ("dec_eq", "dec_lt", "dec_le"):
            found[f"{c}_{op}"] = ("bool", (ty, ty))
        found[f"{c}_of_nat"] = (ty, ("nat",))
        found[f"{c}_to_nat"] = ("nat", (ty,))
    for name, result, given in (("uint8_to_uint64", "u64", "u8"), ("uint32_to_uint64", "u64", "u32"),
                                ("uint64_to_uint32", "u32", "u64"), ("uint64_to_usize", "usize", "u64"),
                                ("usize_to_uint64", "u64", "usize"), ("uint8_to_uint32", "u32", "u8"),
                                ("uint32_to_usize", "usize", "u32")):
        found[name] = (result, (given,))
    found["bool_to_uint64"] = ("u64", ("bool",))
    found["strict_and"] = found["strict_or"] = ("bool", ("bool", "bool"))
    for op in ("add", "sub", "mul"):
        found[f"nat_{op}"] = ("nat", ("nat", "nat"))
    for op in ("dec_eq", "dec_lt", "dec_le"):
        found[f"nat_{op}"] = ("bool", ("nat", "nat"))
    found["string_length"] = ("nat", ("text",))
    found["string_dec_eq"] = ("bool", ("text", "text"))
    found["uint64_to_float"] = ("float", ("u64",))
    found["float_decLt"] = ("bool", ("float", "float"))
    return found


EXTERNS = externs()


class Function:
    def __init__(self, name, params, result, fuel):
        self.name, self.params, self.result, self.fuel = name, params, result, fuel   # params: (kind, owned)
        self.cost = 1

    def shared(self):
        """What a closure of it is, or None: only trees go in, a tree or a closure comes out."""
        plain = self.params and all(kind == "tree" for kind, _ in self.params)
        if plain and (self.result == "tree" or isinstance(self.result, tuple)):
            return ("fun", len(self.params), self.result)
        return None


class Body:
    """One function's body. env: variable -> [kind, owned, parent]; parent is the variable that a
    borrowed one is a part of. kept: variables that a join point still reads: never given away."""
    LIMIT = 300   # calls that one run of a body may cause, at most
    LINES = 150   # statements, about

    def __init__(self, program, function, first=None):
        self.p, self.f, self.random, self.first = program, function, program.random, first
        self.lines, self.next, self.joins, self.calls = [], 0, 0, 0
        self.selves = 0

    def new(self):
        self.next += 1
        return self.next

    def say(self, *fields):
        self.lines.append(" ".join(str(field) for field in fields))

    def value(self, env, kind, text, parent=None, ty=None):
        x = self.new()
        self.say("V", x, ty or ctype(kind), text)
        env[x] = [kind, parent is None and kind not in SCALARS and kind != "float", parent]
        return x

    # ---- What a variable may be used for.
    def of(self, env, wanted):
        return [x for x, (kind, _, _) in env.items() if wanted(kind)]

    def is_tree(self, kind):
        return kind == "tree" or isinstance(kind, int)

    def forget(self, env, x):
        """x is gone, and what was borrowed from it."""
        del env[x]
        for part in [y for y, (_, _, parent) in env.items() if parent == x]:
            if env[part][1]:
                env[part][2] = None
            else:
                self.forget(env, part)

    def take(self, env, kept, x):
        """x for a place that takes it over: given away, or one more reference made."""
        kind, owned, _ = env[x]
        if kind in SCALARS or kind == "float":
            return x
        if self.is_tree(kind) and self.random.random() < .08:
            return "_"   # an erased argument, box 0, which is a leaf
        if owned and x not in kept and self.random.random() < .7:
            self.forget(env, x)
            return x
        check = 1 if ctype(kind) == "tobj" else self.random.randint(0, 1)
        if self.random.random() < .1:
            self.say("I", x, 3, check, 0)
            self.say("D", x, 1, check, 0)
            self.say("D", x, 1, check, 0)
        else:
            self.say("I", x, 1, check, 0)
        return x

    def drop(self, env, x):
        self.say("D", x, 1, 1 if ctype(env[x][0]) == "tobj" else self.random.randint(0, 1), 0)
        self.forget(env, x)

    def find(self, env, kind):
        """A variable of the kind, made when there is none, or now and then."""
        if kind == "tree":
            there = self.of(env, self.is_tree)
        else:
            there = self.of(env, lambda k: k == kind)
        if there and self.random.random() < .8:
            return self.random.choice(there)
        return self.made(env, kind)

    def made(self, env, kind):
        choose = self.random
        if kind in SCALARS and choose.random() < .3:
            return self.value(env, kind, f"fap {choose.choice(self.p.numbers[kind])} 0")
        if kind in SCALARS:
            return self.value(env, kind, f"num {choose.choice(NUMBERS) % 2 ** BITS[kind]}")
        if kind == "bool":
            return self.value(env, "u8", f"num {choose.randint(0, 1)}")
        if kind == "nat":
            return self.value(env, kind, f"num {choose.choice(NATS)}")
        if kind == "text":
            return self.value(env, kind, "str " + choose.choice(("a", "two%20words", "%CE%B1%CE%B2", "long" * 9)))
        if kind == "float":
            return self.value(env, kind, f"fap x.uint64_to_float 1 {self.find(env, 'u64')}")
        if isinstance(kind, tuple):
            return self.closure(env, set(env), kind)
        if self.p.constants and choose.random() < .3:
            return self.value(env, "tree", f"fap {choose.choice(self.p.constants)} 0")
        return self.value(env, 0, f"ctor {info(0)} 0", ty="tobj")

    # ---- Statements that go on.
    def closure(self, env, kept, kind):
        """A closure of this kind: some function of ours, with its first arguments."""
        found = [(f, f.shared()) for f in self.p.closed if f.shared()[2] == kind[2] and f.shared()[1] >= kind[1]]
        f, (_, n, _) = self.random.choice(found)
        given = [self.take(env, kept, self.find(env, "tree")) for _ in range(n - kind[1])]
        return self.value(env, kind, " ".join(map(str, ("pap", f.closure_name, len(given), *given))))

    def construct(self, env, kept, token=None, sums=False):
        find = self.total if sums else self.find
        size = env[token][0][1] if token else None
        tags = [t for t in SHAPES if t and (size is None or size == (len(SHAPES[t]), t == 2))]
        tag = 2 if sums and self.random.random() < .8 else self.random.choice(tags)
        given = [self.take(env, kept, self.find(env, kind)) for kind in SHAPES[tag]]
        given = f"{len(given)} " + " ".join(map(str, given))
        if token:
            self.forget(env, token)
            x = self.value(env, tag, f"reuse {token} {info(tag)} {self.random.randint(0, 1) if size == (0, 0) else 1} "
                                     + given, ty="obj")
        else:
            x = self.value(env, tag, f"ctor {info(tag)} {given}", ty="obj")
        if tag == 2:
            self.say("U", x, 1, find(env, "usize"))
            for ty, offset in ROW:
                self.say("W", x, 2, offset, find(env, ty), ty)
        return x

    def read(self, env, kept):
        there = self.of(env, lambda kind: isinstance(kind, int) and kind)
        if not there:
            return
        x = self.random.choice(there)
        tag = env[x][0]
        if tag == 2 and self.random.random() < .7:
            ty, offset = self.random.choice(ROW + (("usize", None),))
            self.value(env, ty, f"uproj 1 {x}" if offset is None else f"sproj 2 {offset} {x}")
            return
        i = self.random.randrange(len(SHAPES[tag]))
        y = self.value(env, SHAPES[tag][i], f"proj {i} {x}", parent=x)
        if self.random.random() < .5:
            self.say("I", y, 1, 1, 0)
            env[y][1:] = [True, None]

    def compute(self, env, kept):
        for _ in range(self.random.randint(0, 2)):
            self.operation(env)
        return self.operation(env)

    def operation(self, env):
        name = self.random.choice(self.p.names)
        result, given = EXTERNS[name]
        given = [(self.made if self.random.random() < .4 else self.find)(env, kind) for kind in given]
        return self.value(env, "u8" if result == "bool" else result, f"fap x.{name} {len(given)} "
                          + " ".join(map(str, given)))

    def append(self, env, kept):
        a = self.take(env, kept, self.find(env, "text"))
        b = self.find(env, "text")
        self.value(env, "text", f"fap x.string_append 2 {a} {b}")

    def boxes(self, env, kept):
        ty = self.random.choice(SCALARS)
        x = self.value(env, "box", f"box {ty} {self.find(env, ty)}", ty="tobj")
        env[x][0] = "box"
        self.value(env, ty, f"unbox {x}")
        self.drop(env, x)

    def call(self, env, kept, f=None):
        there = [f for f in self.p.functions if self.calls + f.cost < self.LIMIT and f is not self.f]
        if not f and not there:
            return
        f = f or self.random.choice(there)
        # Lent arguments first, each held by a reference of its own, so that none is taken away.
        lent = {}
        for i, (kind, owned) in enumerate(f.params):
            if not owned and kind not in SCALARS and kind not in ("erased", "fuel"):
                x = self.find(env, kind)
                self.say("I", x, 1, 1, 0)
                lent[i] = x
        given = []
        for i, (kind, owned) in enumerate(f.params):
            if kind == "erased":
                given.append("_")
            elif i in lent:
                given.append(lent[i])
            elif kind == "fuel":
                given.append(self.value(env, "nat", f"num {self.random.randint(0, 3)}"))
            else:
                x = self.find(env, kind)
                given.append(self.take(env, kept, x) if owned else x)
        self.calls += f.cost
        self.value(env, f.result, " ".join(map(str, ("fap", f.name, len(given), *given))))
        for x in lent.values():
            self.say("D", x, 1, 1, 0)

    def apply(self, env, kept):
        there = self.of(env, lambda kind: isinstance(kind, tuple))
        if self.calls + 60 > self.LIMIT or not self.p.closed:
            return
        self.calls += 60
        x = self.random.choice(there) if there else self.closure(env, kept, self.random.choice(self.p.closed).shared())
        kind = env[x][0]
        x = self.take(env, kept, x)
        most = kind[1] + (kind[2][1] if isinstance(kind[2], tuple) else 0)
        n = self.random.randint(1, most)
        given = [self.take(env, kept, self.find(env, "tree")) for _ in range(n)]
        if n < kind[1]:
            result = ("fun", kind[1] - n, kind[2])
        elif n == kind[1]:
            result = kind[2]
        else:
            left = kind[2][1] - (n - kind[1])
            result = ("fun", left, kind[2][2]) if left else kind[2][2]
        self.value(env, result, " ".join(map(str, ("ap", x, n, *given))), ty="tobj")

    def reset(self, env, kept):
        there = [x for x in self.of(env, lambda kind: isinstance(kind, int) and kind)
                 if env[x][1] and x not in kept]
        if not there:
            return
        x = self.random.choice(there)
        tag = env[x][0]
        fields = len(SHAPES[tag])
        self.forget(env, x)
        token = self.value(env, "token", f"reset {fields} {x}")
        env[token][0] = ("token", (fields, tag == 2))
        for _ in range(self.random.randint(0, 2)):
            self.random.choice((self.read, self.compute, self.append))(env, kept)
        if self.random.random() < .85:
            self.construct(env, kept, token)
        else:
            self.say("D", token, 1, 1, 0)
            self.forget(env, token)

    def worth(self, env, kind):
        """A value of the kind to give back, of much of what there is."""
        if kind in SCALARS or kind == "nat":
            return self.total(env, kind)
        if kind != "tree" or self.random.random() < .1:
            return self.find(env, kind)
        for _ in range(self.random.randint(0, 2)):
            self.construct(env, set())
        return self.construct(env, set(), sums=True)

    def total(self, env, kind):
        """The sum of the newest variables of the kind."""
        there = self.of(env, lambda k: k == kind)[-8:] or [self.made(env, kind)]
        name = "nat_add" if kind == "nat" else CNAMES[kind] + "_add"
        x = there[0]
        for y in there[1:]:
            x = self.value(env, kind, f"fap x.{name} 2 {x} {y}")
        return x

    # ---- Ways that part and meet.
    def end(self, env, kept, join):
        """The end of a way: a jump, a call of the function itself, or a value."""
        if join:
            j, params, need = join
            given = [self.take(env, need, self.find(env, kind)) for kind in params]
            for x in [x for x in env if env[x][1] and x not in need]:
                if x in env:
                    self.drop(env, x)
            self.say("G", j, len(given), *given)
            return
        again = self.f.fuel and self.selves and self.random.random() < .6
        if again:
            self.selves -= 1
            given = []
            for i, (kind, owned) in enumerate(self.f.params):
                if i == 0:
                    given.append(self.less)
                elif kind == "erased":
                    given.append("_")
                else:
                    x = self.find(env, kind)
                    given.append(x if kind in SCALARS else self.take(env, {self.less}, x))
            for x in [x for x in env if env[x][1] and x != self.less]:
                if x in env:
                    self.drop(env, x)
            x = self.new()
            callee = self.f.name + self.random.choice(("", "", "m"))   # itself, or its twin (twins)
            self.say("V", x, ctype(self.f.result), "fap", callee, len(given), *given)
            if self.f.result == "tree" and self.random.random() < .4:   # not in tail position
                self.say("I", x, 1, 1, 0)
                self.say("V", self.new(), f"obj ctor {info(1)} 2 {x} {x}")
                x = self.next
            self.say("R", x)
            return
        x = self.take(env, set(), self.worth(env, self.f.result))
        for y in [y for y in env if env[y][1]]:
            if y in env:
                self.drop(env, y)
        self.say("R", x)

    def parted(self, env, kept, join, depth):
        """A case: each alternative goes on to an end of its own."""
        if self.random.random() < .2:
            self.by_number(env, kept, join, depth)
            return
        r = self.random.random()
        saved, selves = self.calls, self.selves
        most = saved
        trees = self.of(env, lambda kind: kind == "tree")
        known = self.of(env, lambda kind: isinstance(kind, int) and kind)
        alternatives = []
        if trees and r < .55:
            x = self.random.choice(trees)
            tags = self.random.sample(sorted(SHAPES), self.random.randint(1, 6))
            tags = sorted(tags) if self.random.random() < .7 else tags
            head = f"C T {x} tobj {len(tags) + 1}"
            alternatives = [(f"A {info(tag)}", x, tag) for tag in tags] + [("O", x, "tree")]
        elif known and r < .7:
            x = self.random.choice(known)
            alternatives = [(f"A {info(env[x][0])}", x, env[x][0]), ("O", None, None)]
            head = f"C T {x} obj 2"
        elif r < .85:
            owned = [x for x in known if env[x][1] and x not in kept]
            if owned:
                x = self.random.choice(owned)
                s = self.value(env, "u8", f"isShared {x}")
                head = f"C Bool {s} u8 2"
                alternatives = [("A Bool.false 0 0 0 0", x, "alone"), ("A Bool.true 1 0 0 0", None, None)]
        if not alternatives:
            x = self.compute(env, kept) if self.random.random() < .8 else self.made(env, "u8")
            if env[x][0] != "u8":
                x = self.made(env, "bool")
            n = self.random.randint(1, 4)
            head = f"C E {x} u8 {n + 1}"
            alternatives = [(f"A E.c{i} {i} 0 0 0", None, None) for i in range(n)] + [("O", None, None)]
        self.say(head)
        for line, x, known in alternatives:
            self.say(line)
            here = {y: list(fact) for y, fact in env.items()}
            self.calls, self.selves = saved, selves
            if known == "alone":
                self.alone(here, x)
            elif x is not None:
                if known == 0 and here[x][1] and x not in kept and self.random.random() < .5:
                    here[x][1] = False   # a boxed number needs no letting go
                here[x][0] = known
            elif line == "O" and head.startswith("C T"):
                self.say("Z")
                continue
            self.block(here, kept, join, depth + 1)
            most = max(most, self.calls)
        self.calls = most

    def by_number(self, env, kept, join, depth):
        """A case on a number of any size, with or without an arm for the rest."""
        ty = self.random.choice(SCALARS)
        x = self.find(env, ty)
        there = [n for n in NUMBERS if n < 2 ** min(BITS[ty], 16)]   # (an arm's number has 16 bits)
        tags = self.random.sample(there, self.random.randint(1, 6))
        rest = len(tags) < 2 or self.random.random() < .7
        self.say(f"C E {x} {ty} {len(tags) + rest}")
        saved, selves, most = self.calls, self.selves, self.calls
        for line in [f"A E.c{i} {i} 0 0 0" for i in tags] + ["O"] * rest:
            self.say(line)
            self.calls, self.selves = saved, selves
            self.block({y: list(fact) for y, fact in env.items()}, kept, join, depth + 1)
            most = max(most, self.calls)
        self.calls = most

    def alone(self, env, x):
        """x is not shared: its fields taken out and others put in, or its memory given back."""
        tag = env[x][0]
        for part in [y for y, (_, owned, parent) in env.items() if parent == x and not owned]:
            if part in env:
                self.forget(env, part)
        parts = [self.new() for _ in SHAPES[tag]]
        for i, y in enumerate(parts):
            self.say("V", y, ctype(SHAPES[tag][i]), f"proj {i} {x}")
        if self.random.random() < .3:
            self.say("X", x)
            self.forget(env, x)
        else:
            del env[x]
            for i, kind in enumerate(SHAPES[tag]):
                self.say("S", x, i, self.take(env, set(env), self.find(env, kind)))
            if tag in (1, 6) and self.random.random() < .5:
                tag = 7 - tag
                self.say("T", x, tag)
            env[x] = [tag, True, None]
        for y, kind in zip(parts, SHAPES[tag] if len(parts) == len(SHAPES[tag]) else ()):
            env[y] = [kind, True, None]

    def joined(self, env, kept, join, depth):
        """A join point, its body first; then the way that ends with jumps to it."""
        self.joins += 1
        j = 1000 + self.joins
        params = [self.random.choice(("tree", "tree", "nat", "u64", "u8", "text"))
                  for _ in range(self.random.randint(0, 3))]
        need = {x for x in env if self.random.random() < .5 or x in kept}
        for x in list(need):   # with a borrowed variable goes what it is a part of
            while env[x][2] is not None and not env[x][1]:
                x = env[x][2]
                need.add(x)
        names = [self.new() for _ in params]
        self.say("J", j, len(params), *(f"{x} 0 {ctype(kind)}" for x, kind in zip(names, params)))
        inner = {x: list(env[x]) for x in env if x in need}
        for x, kind in zip(names, params):
            inner[x] = [kind, kind not in SCALARS, None]
        saved, selves = self.calls, self.selves
        self.block(inner, kept, join, depth + 1)
        self.selves = selves // 2
        self.block(env, need, (j, params, need), depth + 1)
        self.selves = 0

    def block(self, env, kept, join, depth=0):
        steps = (self.construct, self.construct, self.read, self.read, self.read, self.compute, self.compute,
                 self.append, self.boxes, self.call, self.call, self.apply, self.reset)
        depth += 9 * (len(self.lines) > self.LINES)   # long enough: only the ends that are missing
        for _ in range(self.random.randint(0, 9 if depth < 2 else 4 if depth < 9 else 0)):
            self.random.choice(steps)(env, kept)
            if self.random.random() < .1:   # one that is let go early
                there = [x for x in env if env[x][1] and x not in kept]
                if there:
                    self.drop(env, self.random.choice(there))
        r = self.random.random()
        if depth < 5 and r < .5:
            self.parted(env, kept, join, depth)
        elif depth < 4 and r < .7:
            self.joined(env, kept, join, depth)
        else:
            self.end(env, kept, join)

    def text(self):
        env = {}
        fields = []
        for kind, owned in self.f.params:
            x = self.new()
            fields.append(f"{x} {0 if owned else 1} "
                          + ("tobj" if kind == "fuel" else "erased" if kind == "erased" else ctype(kind)))
            if kind not in ("erased", "fuel"):
                env[x] = [kind, owned and kind not in SCALARS and kind != "float", None]
        self.say("F", self.f.name, ctype(self.f.result), len(fields), *fields)
        if self.f.fuel:
            zero, stop, one = self.new(), self.new(), self.new()
            self.say("V", zero, "tobj num 0")
            self.say("V", stop, f"u8 fap x.nat_dec_eq 2 1 {zero}")
            self.say("C Bool", stop, "u8 2")
            self.say("A Bool.true 1 0 0 0")
            self.block({x: list(fact) for x, fact in env.items()}, set(), None, 2)
            last = self.calls
            self.say("O")
            self.say("V", one, "tobj num 1")
            self.less = self.new()
            self.say("V", self.less, f"tobj fap x.nat_sub 2 1 {one}")
            self.selves = 1
            self.calls = 0
            self.block(env, set(), None, 0)
            self.f.cost = 4 * (self.calls + last + 1)
        else:
            for _ in range(2 if self.first else 0):
                self.call(env, set(), self.first)
            self.block(env, set(), None, 0)
            self.f.cost = self.calls + 1
        return "\n".join(self.lines)


class Program:
    def __init__(self, seed):
        self.random = random.Random(seed)
        self.functions, self.closed, self.constants, self.out = [], [], [], []
        self.numbers = {ty: [] for ty in SCALARS}
        self.names = [name for name in EXTERNS if name != "uint64_to_float"]
        self.declared = 0

    def emit(self, text):
        self.out.append(text)
        self.declared += text.startswith("F ")

    def boxed(self, f):
        """The function that a closure of f calls: it owns all its arguments (Lean's _boxed)."""
        if all(owned for _, owned in f.params):
            f.closure_name = f.name
            return
        f.closure_name = f"{f.name}._boxed"
        n = len(f.params)
        lines = [f"F {f.closure_name} {ctype(f.result)} {n} "
                 + " ".join(f"{i + 1} 0 tobj" for i in range(n)),
                 f"V {n + 1} {ctype(f.result)} fap {f.name} {n} " + " ".join(str(i + 1) for i in range(n))]
        lines += [f"D {i + 1} 1 1 0" for i, (_, owned) in enumerate(f.params) if not owned]
        self.emit("\n".join(lines + [f"R {n + 1}"]))

    def function(self, name, params, result, fuel=False, first=None):
        f = Function(name, params, result, fuel)
        self.emit(Body(self, f, first).text())
        if fuel:   # a twin that calls it, and that it calls
            self.emit(self.twin(f))
        if f.shared() and not fuel and f.cost < 60:
            self.boxed(f)
            self.closed.append(f)
        return f

    def twin(self, f):
        """f once more under a second name, each calling the other where it called itself or the other."""
        names = {f.name: f.name + "m", f.name + "m": f.name}
        lines = [line.split(" ") for line in self.out[-1].split("\n")]
        for fields in lines:
            i = 1 if fields[0] == "F" else 4
            if fields[0] in "FV" and len(fields) > i and (i == 1 or fields[3] == "fap"):
                fields[i] = names.get(fields[i], fields[i])
        return "\n".join(" ".join(fields) for fields in lines)

    def scalars(self):
        """Constants that are numbers, 0 and the largest too, some computed at their first read."""
        for ty in SCALARS:
            for n in (0, 1, 2 ** BITS[ty] - 1):
                name = f"K.{ty}{n}"
                if self.random.random() < .5:
                    self.emit(f"L {name}")
                self.emit(f"F {name} {ty} 0\nV 1 {ty} num {n}\nV 2 {ty} fap x.{CNAMES[ty]}_add 2 1 1\n"
                          f"V 3 {ty} fap x.{CNAMES[ty]}_sub 2 2 1\nR 3")
                self.numbers[ty].append(name)

    def parameters(self):
        n = self.random.choice((1, 1, 2, 2, 3, 3, 4, 5, 8, 14, 21))
        if self.random.random() < .4:
            return [("tree", self.random.random() < .7) for _ in range(self.random.choice((n, 17, 19)) if n > 5 else n)]
        kinds = ("tree", "tree", "tree", "nat", "text", ("fun", 1, "tree"), "erased") + SCALARS
        return [(self.random.choice(kinds), self.random.random() < .7) for _ in range(n)]

    def text(self, functions):
        self.out = [HEAD, "M Random 0"]
        for name, (result, given) in {**EXTERNS, "string_append": ("text", ("text", "text"))}.items():
            fields = " ".join(f"{i + 1} {0 if name == 'string_append' and not i else 1} {ctype(kind)}"
                              for i, kind in enumerate(given))
            self.emit(f"E x.{name} {ctype(result)} {len(given)} {fields} 1 standard all lean_{name}")
        self.scalars()
        first = Function("R.first", [("tree", True)], "tree", False)
        self.emit("F R.first tobj 1 1 0 tobj\nR 1")
        self.boxed(first)
        second = Function("R.second", [("tree", False), ("tree", True)], "tree", False)
        self.emit("F R.second tobj 2 1 1 tobj 2 0 tobj\nR 2")
        self.boxed(second)
        self.closed += [first, second]
        for k in range(functions):
            if k % 7 == 3:
                name = f"R.c{k}"   # computed at its first read, or when the program is loaded
                if self.random.random() < .5:
                    self.emit(f"L {name}")
                self.function(name, [], "tree")
                self.constants.append(name)
            elif k % 5 == 4:
                params = [("fuel", False)] + [(kind, True) for kind, _ in self.parameters()]
                self.functions.append(self.function(f"R.f{k}", params, self.random.choice(("tree", "tree", "nat", "u64")),
                                                    True))
            else:
                result = self.random.choice(("tree", "tree", "tree", "nat", "u64", "u32", "u8", "text",
                                             ("fun", 1, "tree"), ("fun", 2, "tree")))
                self.functions.append(self.function(f"R.f{k}", self.parameters(), result))
            self.function(f"R.run{k}", [("tree", True)], "tree", first=self.functions[-1])
        self.out.append(f"end 1 {self.declared} {len(EXTERNS) + 1}")
        return "\n".join(self.out) + "\n"


if __name__ == "__main__":
    import sys
    sys.stdout.write(Program(int(sys.argv[1])).text(int(sys.argv[2])))
