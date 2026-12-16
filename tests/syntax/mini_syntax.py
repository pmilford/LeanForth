#!/usr/bin/env python3
"""Write the small grammar tests/syntax/mini.syntax.ndjson (converter slice 1a).

Usage: python3 tests/syntax/mini_syntax.py tests/syntax/mini.syntax.ndjson

The parser's unit tests (tests/syntax/parse.fs) run on this grammar, in the
syntax data's format (docs/programming/SYNTAX_DATA.md): five categories and
parsers that use every combinator the data names, built by hand here in the
shapes scripts/export_syntax.lean writes for Lean's own parsers (no Lean
needed). Pinned Lean's trees are the measure's (tests/syntax/check_parse.py);
this grammar pins each combinator's outcomes. Prints the record counts.
"""
import json, hashlib, sys
def sym(t): return ["symbolNoAntiquot", t]
def uni(a, b, p=False): return ["unicodeSymbolNoAntiquot", a, b, p]
def seq(*ps):
    r = ps[-1]
    for p in reversed(ps[:-1]): r = ["andthen", p, r]
    return r
def cat(c, n=0): return ["categoryParser", c, n]
def lead(k, p, prec=1024): return ["leadingNode", k, prec, p]
def trail(k, p, prec=1024, lhs=0): return ["trailingNode", k, prec, lhs, p]
def cached(k, p): return ["withCache", k, p]
ident = ["identNoAntiquot"]
P = {}      # parser name -> tree
R = []      # (kind, category, first, parser, prio, scope)
def L(name, c, first, tree, prio=1000, scope=None, kind="leading"):
    P[name] = tree; R.append((kind, c, first, name, prio, scope))
def T(name, c, first, tree, prio=1000): L(name, c, first, tree, prio, None, "trailing")
P["Mini.identP"] = ident
L("Mini.var", "term", ["ident"], seq(["checkPrec", 1024], ["ref", "Mini.identP"]))
L("Mini.num", "term", ["num"], seq(["checkPrec", 1024], ["numLitNoAntiquot"]))
L("Mini.str", "term", ["str"], ["strLitNoAntiquot"])
L("Mini.char", "term", ["char"], ["charLitNoAntiquot"])
L("Mini.sci", "term", ["scientific"], ["scientificLitNoAntiquot"])
L("Mini.nameLit", "term", ["name"], ["nameLitNoAntiquot"])
L("Mini.paren", "term", ["("], cached("Mini.paren", lead("Mini.paren",
    seq(sym("("), ["withoutPosition", ["withoutForbidden", cat("term")]], sym(")")))))
L("Mini.tuple", "term", ["("], lead("Mini.tuple", seq(sym("("), cat("term"), sym(", "),
    ["sepBy1NoAntiquot", cat("term"), sym(", "), False], sym(")"))))
L("Mini.hygienic", "term", ["("], lead("Mini.hygienic", seq(sym("("), ["hygieneInfoNoAntiquot"], sym("·"), sym(")"))))
L("Mini.fun", "term", ["λ", "fun"], lead("Mini.fun", seq(uni("λ", "fun"), ["many1NoAntiquot", ident],
    uni("↦", "=>"), cat("term")), 1022))
L("Mini.anon", "term", ["⟨"], lead("Mini.anon", seq(sym("⟨"), ["sepByNoAntiquot", cat("term"), sym(", "), True], sym("⟩"))))
L("Mini.list", "term", ["["], lead("Mini.list", seq(sym("["),
    ["withoutPosition", ["sepBy1NoAntiquot", cat("term"), sym(", "), False]], sym("]"))))
L("Lean.Parser.Term.dotIdent", "term", ["."], lead("Lean.Parser.Term.dotIdent",
    seq(sym("."), ["checkNoWsBefore", "no space before"], ["rawIdentNoAntiquot"])))
L("Mini.do", "term", ["do"], lead("Mini.do", seq(sym("do "), cat("term"))))
L("Mini.for", "term", ["for"], lead("Mini.for", seq(sym("for "), ["withForbidden", "do", cat("term")], sym(" do "), cat("term"))))
L("Mini.match", "term", ["match"], lead("Mini.match", seq(sym("match "), ["withForbiddens", ["with", "do"], cat("term")],
    sym(" with "), cat("term"))))
L("Mini.by", "term", ["by"], lead("Mini.by", seq(sym("by "), ["sepBy1NoAntiquot", cat("tactic"), sym("; "), False])))
L("Mini.star", "term", ["★"], lead("Mini.star", sym("★")), scope="Mini.Sc")
L("Mini.star2", "term", ["☆"], lead("Mini.star2", sym("☆")), scope="Mini.Sd")
L("Mini.interp", "term", ["%%"], ["interpolatedStr", cat("term")])
L("Mini.stack", "term", ["%!"], ["parserOfStack", 0, 0])
L("Mini.reset", "term", ["#r"], lead("Mini.reset", ["withResetCache", seq(sym("#r"), cat("term"))]))
L("Mini.expected", "term", ["#e"], lead("Mini.expected", ["setExpected", ["thing"], seq(sym("#e"), ident)]))
L("Mini.skip", "term", ["#s"], lead("Mini.skip", seq(sym("#s"), ["skip"], ["pushNone"])))
L("Mini.unbox", "term", ["#u"], lead("Mini.unbox", seq(sym("#u"), ["many1Unbox", ident])))
L("Mini.look", "term", ["#l"], lead("Mini.look", seq(sym("#l"), ["lookahead", ident], ident)))
L("Mini.nf", "term", ["#n"], lead("Mini.nf", seq(sym("#n"), ["notFollowedBy", sym("#n"), "nested"], cat("term"))))
L("Mini.atomic", "term", ["#a"], lead("Mini.atomic", seq(sym("#a"),
    ["orelse", ["atomic", seq(ident, sym(" : "))], ["pushNone"]], cat("term"))))
L("Mini.opt", "term", ["#o"], lead("Mini.opt", seq(sym("#o"), ["optionalNoAntiquot", sym("!")], ident)))
L("Mini.block", "term", ["#b"], lead("Mini.block", seq(sym("#b"), ["withPosition", ["many1NoAntiquot",
    seq(["checkColGe", "column"], ["checkLineEq", "line"], ident)]])))
L("Mini.column", "term", ["#q"], lead("Mini.column", seq(sym("#q"), ["withPosition", seq(ident, ["manyNoAntiquot",
    seq(["checkLinebreakBefore", "line break"], ["checkColEq", "column"], ident)])])))
L("Mini.after", "term", ["#p"], lead("Mini.after", seq(sym("#p"), ["withPositionAfterLinebreak",
    seq(["checkColGe", "column"], ident)])))
L("Mini.hex", "term", ["#h"], lead("Mini.hex", seq(sym("#h"), ["hexnumNoAntiquot"])))
L("Mini.raw", "term", ["#w"], lead("Mini.raw", seq(sym("#w"), ["rawCh", "x", False], ["rawCh", "y", True])))
L("Mini.saved", "term", ["#!"], lead("Mini.saved", ["withPosition", seq(sym("#!"), ["errorAtSavedPos", "saved", True])]))
L("Mini.space", "term", ["#x"], lead("Mini.space", seq(sym("#x"), ["checkWsBefore", "space"], ident)))
# A low left side (trailing parsers check it), two parsers of one token
# that end at one place, one failing (longest match prefers the other),
# and two pairs that parse a term at one place at two precedences (the
# cache keeps each apart), in both orders.
L("Mini.low", "term", ["#g"], lead("Mini.low", seq(sym("#g"), cat("term", 1024)), 1022))
L("Mini.tFail", "term", ["#t"], lead("Mini.tFail", seq(sym("#t"), ident, sym(")"))))
L("Mini.tOk", "term", ["#t"], lead("Mini.tOk", seq(sym("#t"), ident)))
L("Mini.kHigh", "term", ["#k"], lead("Mini.kHigh", seq(sym("#k"), cat("term", 66), sym(";"))))
L("Mini.kLow", "term", ["#k"], lead("Mini.kLow", seq(sym("#k"), cat("term"))))
L("Mini.jLow", "term", ["#j"], lead("Mini.jLow", seq(sym("#j"), cat("term"))))
L("Mini.jHigh", "term", ["#j"], lead("Mini.jHigh", seq(sym("#j"), cat("term", 66), sym(";"))))
T("Mini.app", "term", None, trail("Mini.app", ["many1NoAntiquot",
    seq(["checkWsBefore", "space"], ["checkColGt", "column"], cat("term", 1024))], 1023, 1024))
T("Mini.add", "term", ["+"], trail("Mini.add", seq(sym(" + "), cat("term", 66)), 65))
T("Mini.mul", "term", ["*"], trail("Mini.mul", seq(sym(" * "), cat("term", 71)), 70))
T("Mini.lt", "term", ["<"], trail("Mini.lt", seq(sym(" < "), cat("term", 51)), 50))
T("Mini.shl", "term", ["<<"], trail("Mini.shl", seq(sym(" << "), cat("term", 76)), 75))
T("Lean.Parser.Term.proj", "term", ["."], trail("Lean.Parser.Term.proj", seq(["checkNoWsBefore", "no space before"],
    sym("."), ["orelse", ["fieldIdx"], ["rawIdentNoAntiquot"]])))
T("Mini.bang", "term", ["!"], trail("Mini.bang", seq(["checkStackTop", "Lean.Parser.Term.isIdent", "expected identifier"],
    ["checkNoWsBefore", "no space before"], sym("!"))))
T("Mini.quest", "term", ["?"], trail("Mini.quest", seq(["checkStackTop", "Lean.Parser.Term.isIdentOrDotIdentOrProj",
    "expected identifier"], sym("?"))))
L("Mini.exact", "tactic", ["exact"], lead("Mini.exact", seq(["nonReservedSymbolNoAntiquot", "exact", False], cat("term"))))
L("Mini.done", "tactic", ["done"], lead("Mini.done", ["nonReservedSymbolNoAntiquot", "done", False]))
L("Mini.simp", "attr", ["simp"], lead("Mini.simp", ["nonReservedSymbolNoAntiquot", "simp", False]))
L("Mini.attrId", "attr", ["ident"], lead("Mini.attrId", ident))
L("Mini.stxStr", "stx", ["str"], lead("Mini.stxStr", ["strLitNoAntiquot"]))
P["Lean.Parser.Command.theorem"] = lead("Lean.Parser.Command.theorem",
    seq(sym("theorem "), ident, sym(" : "), cat("term"), sym(" := "), cat("term")))
L("Lean.Parser.Command.declaration", "command", ["theorem"], lead("Lean.Parser.Command.declaration",
    seq(["pushNone"], ["ref", "Lean.Parser.Command.theorem"])))
P["Lean.Parser.Command.openSimple"] = lead("Lean.Parser.Command.openSimple", ["many1NoAntiquot",
    seq(["checkColGt", "column"], ident)])
P["Lean.Parser.Command.openScoped"] = lead("Lean.Parser.Command.openScoped", seq(sym("scoped "), ["many1NoAntiquot", ident]))
L("Lean.Parser.Command.open", "command", ["open"], lead("Lean.Parser.Command.open", seq(sym("open "),
    ["orelse", ["ref", "Lean.Parser.Command.openScoped"], ["ref", "Lean.Parser.Command.openSimple"]])))
L("Lean.Parser.Command.namespace", "command", ["namespace"], lead("Lean.Parser.Command.namespace", seq(sym("namespace "), ident)))
L("Lean.Parser.Command.section", "command", ["section"], lead("Lean.Parser.Command.section",
    seq(sym("section"), ["optionalNoAntiquot", ident])))
L("Lean.Parser.Command.end", "command", ["end"], lead("Lean.Parser.Command.end", seq(sym("end"), ["optionalNoAntiquot", ident])))
T("Lean.Parser.Command.in", "command", ["in"], trail("Lean.Parser.Command.in", seq(sym(" in "), cat("command"))))
L("Mini.eval", "command", ["#eval"], lead("Mini.eval", seq(sym("#eval "), cat("term"))))
L("Mini.doc", "command", ["/--"], lead("Mini.doc", seq(sym("/--"), ["Command.commentBody"])))
L("Mini.attrs", "command", ["@["], lead("Mini.attrs", seq(sym("@["), ["sepBy1NoAntiquot", cat("attr"), sym(", "), False], sym("]"))))
L("Mini.syntax", "command", ["#stx"], lead("Mini.syntax", seq(sym("#stx "), cat("syntax"))))
P["Mini.import"] = lead("Mini.import", seq(sym("import "), ident))
P["Lean.Parser.Module.header"] = cached("Lean.Parser.Module.header", lead("Lean.Parser.Module.header",
    ["manyNoAntiquot", ["ref", "Mini.import"]]))
cats = [("attr", "symbol"), ("command", "default"), ("stx", "default"), ("tactic", "both"), ("term", "default")]
toks = set()
def collect(t):
    if isinstance(t, list) and t:
        if t[0] == "symbolNoAntiquot": toks.add(t[1].strip())
        elif t[0] == "unicodeSymbolNoAntiquot": toks.add(t[1].strip()); toks.add(t[2].strip())
        else:
            for a in t[1:]: collect(a)
for t in P.values(): collect(t)
kinds = {"ident", "num", "str", "char", "scientific", "name"}
for r in R:
    for k in r[2] or []:
        if k not in kinds: toks.add(k)
toks.discard("★"); toks.discard("☆")
lines = [{"token": {"text": t}} for t in sorted(toks)] + [{"token": {"scope": "Mini.Sc", "text": "★"}},
    {"token": {"scope": "Mini.Sd", "text": "☆"}}]
lines += [{"category": {"behavior": b, "name": n}} for n, b in cats]
for kind, c, first, name, prio, scope in R:
    r = {"category": c, "first": first, "parser": name, "prio": prio}
    if scope: r["scope"] = scope
    lines.append({kind: r})
lines += [{"parser": {"name": n, "tree": t}} for n, t in P.items()]
recs = [json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode() + b"\n" for r in lines]
counts = dict.fromkeys(["category", "leading", "parser", "token", "trailing"], 0)
for r in lines: counts[next(iter(r))] += 1
head = {"syntax_data": {"export_sha256": None, "format": "leanforth-syntax-data", "format_version": "1",
    "lean_githash": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc", "lean_version": "4.35.0", "modules": ["Mini"],
    "records": counts, "records_sha256": hashlib.sha256(b"".join(recs)).hexdigest()}}
with open(sys.argv[1], "wb") as f:
    f.write(json.dumps(head, sort_keys=True, separators=(",", ":")).encode() + b"\n"); f.writelines(recs)
print(counts)
