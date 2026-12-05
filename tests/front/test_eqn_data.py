#!/usr/bin/env python3
"""Tests of format 4.2's equation data (simp family, data piece D; docs/programming/
ELABORATION_DATA.md, "Format 4.2: the equation data"), outside Forth:

  python3 tests/front/test_eqn_data.py [--write-fixtures]

1. The fixtures of tests/front/eqn-data/ (read by tests/front/eqn-data.fs, the reader's unit
   tests): a good file of the equation test slice's own records (tests/front/eqns-slice.elab.
   ndjson, which scripts/export-elab.sh wrote with ELAB_FORMAT=4.2 for tests/front/
   eqns-slice.ndjson, cut by scripts/export-slice.py from Init's export with its equations,
   roots tests/front/eqns-slice.roots) and one damaged copy per refusal, each a format-4.2
   file whose header counts its records. --write-fixtures writes them; without it, each must
   be as this file writes it.
2. The finisher's equation part (scripts/export_simp.py's eqn_records): records kept (an
   eq_def of a definition no recursive record names among them: the library's own, as
   Int.natAbs.eq_def), an eqns_left_out for a definition or matcher whose theorems the export
   lacks, pinned Lean's own eqns_left_out (a realization that threw) kept once, records of
   declarations the export lacks dropped, and its refusal (a theorem of the export that is no
   theorem); the moves kept, or left out when not known, and a record of no equations and no
   eq_def without them written as eqns_left_out; its split refusing an eqns record with three
   of the four moves members.
3. tests/front/check_eqn_moves.py's model of eqns.fs's counter (which make reference-eqn-moves
   compares with pinned Lean's on all of Init each night) against the Forth's own moves: each
   "moves" line of tests/front/tactics/simp-unfold/test.fs, which measures src/front/eqns.fs
   call by call over the data of the elab-open line above it, gives the same moves in the
   model (-1 where the counter is not known), so a change to either that the other lacks
   fails here or there (slice 3b).
"""
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import export_elab as ee  # noqa: E402
import export_simp as es  # noqa: E402
sys.path.insert(0, str(ROOT / "tests/front"))
import check_eqn_moves as cem  # noqa: E402

DATA = ROOT / "tests/front/eqns-slice.elab.ndjson"
SLICE = ROOT / "tests/front/eqns-slice.ndjson"
FIXTURES = ROOT / "tests/front/eqn-data"
LINES = DATA.read_text(encoding="utf-8").split("\n")
HEAD = json.loads(LINES[0])["elab_data"]


def kind(line):
    return next(iter(json.loads(line)))


OWN = [r for r in LINES[1:] if r and kind(r) in es.EQN_KINDS]
# The matcher records of the matchers with templates (their match_eqns records need them).
TEMPLATED = [json.loads(r)["match_eqns"]["matcher"] for r in OWN if kind(r) == "match_eqns"]
MATCHERS = [r for r in LINES if r.startswith('{"matcher":') and json.loads(r)["matcher"]["name"] in TEMPLATED]
GOOD = MATCHERS + [r for r in OWN if kind(r) != "eqns_left_out"] + \
    [r for r in OWN if kind(r) == "eqns_left_out"][:2]
E_ADD = next(r for r in GOOD if r.startswith('{"eqns":') and '"name":["Nat","add"]' in r)
E_BNE = next(r for r in GOOD if r.startswith('{"eqns":') and '"name":["bne"]' in r)
M_POW = next(r for r in GOOD if r.startswith('{"match_eqns":') and '"matcher":["Nat","pow","match_1"]' in r)
R_ADD = '{"recursive":{"name":["Nat","add"]}}'
X_PROD = next(r for r in GOOD if r.startswith('{"ext":') and '"Prod","ext"' in r)
B_BNE = '{"backward_defeq":{"name":["bne","eq_1"]}}'
L_ONE = next(r for r in GOOD if r.startswith('{"eqns_left_out":'))
L_BNE = '{"eqns_left_out":{"name":["bne"]}}'
L_POW_M = '{"eqns_left_out":{"name":["Nat","pow","match_1"]}}'


def no_moves(line):
    """An eqns record's line as the exporter wrote it before 2026-12-04: no moves members."""
    body = json.loads(line)["eqns"]
    return ee.text({"eqns": {k: v for k, v in body.items() if k not in es.MOVES}})


def assemble(lines, version="4.2"):
    """A file of lines for the test slice, its header counting them."""
    body = "".join(r + "\n" for r in lines)
    counts = {k: 0 for k in HEAD["records"]}
    for line in lines:
        counts[kind(line)] += 1
    if version == "4.1":
        for k in es.EQN_KINDS:
            del counts[k]
    head = dict(HEAD, format_version=version, records=counts,
                records_sha256=hashlib.sha256(body.encode()).hexdigest())
    return ee.text({"elab_data": head}) + "\n" + body


def swap(old, new):
    assert old in GOOD and new != old, old
    return assemble([new if r == old else r for r in GOOD])


def at(record):
    """A record's line in GOOD's file (the header is line 1)."""
    return GOOD.index(record) + 2


# name: (file text, outcome, line, code), as tests/front/eqn-data.fs expects them.
CASES = {
    "good": (assemble(GOOD), "ok", 0, 0),
    "v41-recursive": (assemble(GOOD, "4.1"), "invalid", len(MATCHERS) + 2, 11),
    "eqns-order": (swap(E_ADD, E_ADD.replace('"eq_1"],["Nat","add","eq_2"]',
                                             '"eq_2"],["Nat","add","eq_1"]')), "invalid", at(E_ADD), 37),
    "eqns-other": (swap(E_ADD, E_ADD.replace('["Nat","add","eq_2"]', '["bne","eq_1"]')),
                   "invalid", at(E_ADD), 37),
    "unfold-eq1": (swap(E_ADD, E_ADD.replace('"unfold":["Nat","add","eq_def"]',
                                             '"unfold":["Nat","add","eq_1"]')), "invalid", at(E_ADD), 37),
    "unfold-other": (swap(E_ADD, E_ADD.replace('"unfold":["Nat","add","eq_def"]', '"unfold":["bne","eq_1"]')),
                     "invalid", at(E_ADD), 37),
    "unfold-demand": (swap(E_BNE, E_BNE.replace('"unfold_on_demand":false', '"unfold_on_demand":true')),
                      "invalid", at(E_BNE), 37),
    # No equations and no eq_def: only with the moves (getEqnsFor?'s `some #[]`, as
    # PEmpty.elim's record in GOOD); without them, refused.
    "eqns-none": (swap(E_BNE, no_moves(E_BNE.replace('[["bne","eq_1"]]', "[]"))), "invalid", at(E_BNE), 37),
    # The moves (2026-12-04): all four members or none, each a list of declarations.
    "moves-some": (swap(E_ADD, E_ADD.replace(',"unfold_moves":[["Nat","add","eq_def"]]', "")),
                   "invalid", at(E_ADD), 10),
    "moves-list": (swap(E_ADD, E_ADD.replace('"unfold_moves":[["Nat","add","eq_def"]]', '"unfold_moves":0')),
                   "invalid", at(E_ADD), 10),
    "moves-unknown": (swap(E_ADD, E_ADD.replace('"unfold_moves":[["Nat","add","eq_def"]]',
                                                '"unfold_moves":[["Nat","add","eq_9"]]')),
                      "invalid", at(E_ADD), 12),
    "moves-extra": (swap(E_BNE, E_BNE.replace('"eqns_brings":[]', '"eqns_brings":[],"eqns_also":[]')),
                    "invalid", at(E_BNE), 10),
    "eqns-twice": (assemble(GOOD + [E_BNE]), "invalid", len(GOOD) + 2, 53),
    "eqns-thm": (swap(E_BNE, E_BNE.replace('"name":["bne"]', '"name":["bne","eq_1"]')),
                 "invalid", at(E_BNE), 14),
    "eqns-def": (swap(E_BNE, E_BNE.replace('"eqns":[["bne","eq_1"]]', '"eqns":[["bne"]]')),
                 "invalid", at(E_BNE), 14),
    "eqns-unknown": (swap(E_BNE, E_BNE.replace('"eqns":[["bne","eq_1"]]', '"eqns":[["bne","eq_9"]]')),
                     "invalid", at(E_BNE), 12),
    "eqns-flag": (swap(E_BNE, E_BNE.replace('"on_demand":false', '"on_demand":0')),
                  "invalid", at(E_BNE), 10),
    "eqns-member": (swap(E_BNE, E_BNE.replace(',"unfold_on_demand":false', "")),
                    "invalid", at(E_BNE), 10),
    "match-module": (swap(M_POW, M_POW.replace('"module":["LeanForthEqns"]', '"module":["Other"]')),
                     "invalid", at(M_POW), 10),
    "match-module-two": (swap(M_POW, M_POW.replace('"module":["LeanForthEqns"]', '"module":["LeanForthEqns","X"]')),
                         "invalid", at(M_POW), 10),
    "match-thm": (swap(M_POW, M_POW.replace('"matcher":["Nat","pow","match_1"]', '"matcher":["bne","eq_1"]')),
                  "invalid", at(M_POW), 14),
    "match-split": (swap(M_POW, M_POW.replace(
        '"splitter":["_private","LeanForthEqns",0,"Nat","pow","match_1","splitter"]', '"splitter":["bne"]')),
        "invalid", at(M_POW), 37),
    "match-split-thm": (swap(M_POW, M_POW.replace('"match_1","splitter"]', '"match_1","eq_2"]')),
                        "invalid", at(M_POW), 14),
    "match-order": (swap(M_POW, M_POW.replace('"match_1","eq_1"],["_private"', '"match_1","eq_2"],["_private"', 1)
                         .replace('"match_1","eq_2"]],', '"match_1","eq_1"]],')), "invalid", at(M_POW), 37),
    "match-not": (swap(M_POW, M_POW.replace('"matcher":["Nat","pow","match_1"]', '"matcher":["bne"]')),
                  "invalid", at(M_POW), 14),
    "rec-twice": (assemble(GOOD + [R_ADD]), "invalid", len(GOOD) + 2, 53),
    "rec-thm": (swap(R_ADD, '{"recursive":{"name":["bne","eq_1"]}}'), "invalid", at(R_ADD), 14),
    "ext-cut": (swap(X_PROD, X_PROD.replace(',"star","star"', "")), "invalid", at(X_PROD), 30),
    "ext-twice": (assemble(GOOD + [X_PROD]), "invalid", len(GOOD) + 2, 53),
    "back-def": (swap(B_BNE, '{"backward_defeq":{"name":["bne"]}}'), "invalid", at(B_BNE), 14),
    "left-twice": (assemble(GOOD + [L_ONE]), "invalid", len(GOOD) + 2, 53),
    # A declaration left out and given equations or templates (review simp-family-1-d L4),
    # either record first.
    "left-eqns": (assemble(GOOD + [L_BNE]), "invalid", len(GOOD) + 2, 53),
    "eqns-left": (assemble([L_BNE] + GOOD), "invalid", at(E_BNE) + 1, 53),
    "left-match": (assemble(GOOD + [L_POW_M]), "invalid", len(GOOD) + 2, 53),
}


# Whole files other tests load: the slice's own data with Nat.add's smart-unfolding record
# dropped, so that a recursive definition has equations and no smart unfolding
# (tests/front/tactics/simp-unfold/test.fs: mkSimpEntryOfDeclToUnfold's unfoldEvenWithEqns
# false, the name not to unfold).
FULL = [r for r in LINES[1:] if r]
S_ADD = next(r for r in FULL if r.startswith('{"sunfold":') and '"name":["Nat","add"]' in r)
# And the slice's data as the exporter wrote it before review simp-family-2 B1: no eq_def for
# Int.natAbs, which is not recursive, though the library holds Int.natAbs.eq_def
# (tests/front/tactics/unfold/test.fs: unsupported, never delta).
E_ABS = next(r for r in FULL if r.startswith('{"eqns":') and '"name":["Int","natAbs"]' in r)
OLD_ABS = E_ABS.replace('"unfold":["Int","natAbs","eq_def"]', '"unfold":null')
assert OLD_ABS != E_ABS
# And the slice's data with no moves (as the exporter wrote it before 2026-12-04): every
# on-demand realization leaves the helper counter not known (tests/front/tactics/simp-unfold/
# test.fs; review simp-family-2 re-check R1).
OLD_MOVES = [no_moves(r) if r.startswith('{"eqns":') else r for r in FULL
             if not r.startswith('{"eqns":{"eqns":[],')]   # nor a record of some #[]
assert OLD_MOVES != FULL
# And that data with Nat.add's eq_def held by the library and its equations on demand: unfold
# leaves the counter known, simp [Nat.add] does not (re-check R3: each call's own flag).
OLD_ADD = next(r for r in OLD_MOVES if r.startswith('{"eqns":') and '"name":["Nat","add"]' in r)
HELD_ADD = OLD_ADD.replace('"unfold_on_demand":true', '"unfold_on_demand":false')
assert HELD_ADD != OLD_ADD
WHOLE = {"no-sunfold-add": assemble([r for r in FULL if r != S_ADD]),
         "no-unfold-natabs": assemble([OLD_ABS if r == E_ABS else r for r in FULL]),
         "no-moves": assemble(OLD_MOVES),
         "held-def-add": assemble([HELD_ADD if r == OLD_ADD else r for r in OLD_MOVES])}


def fail(message):
    print(f"test_eqn_data.py: FAIL: {message}", file=sys.stderr)
    sys.exit(1)


def fixtures(write):
    FIXTURES.mkdir(exist_ok=True)
    texts = [(name, case[0]) for name, case in CASES.items()] + list(WHOLE.items())
    for name, data in texts:
        path = FIXTURES / f"{name}.elab.ndjson"
        if write:
            path.write_text(data, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != data:
            fail(f"{path.relative_to(ROOT)} is not as this file writes it (--write-fixtures)")


def raw(kind_, **body):
    return kind_, body


def finisher_cases():
    """export_simp.eqn_records on hand-made raw records against the test slice."""
    decls = ee.export_decls(SLICE)[0]
    eqns = raw("eqns", name=["Nat", "add"], eqns=[["Nat", "add", "eq_1"], ["Nat", "add", "eq_2"]],
               on_demand=True, unfold=["Nat", "add", "eq_def"], unfold_on_demand=True)
    # Nat.mul is in the slice, its equation not (the slice's roots name Nat.pow's since
    # simp family slice 2).
    mul = raw("eqns", name=["Nat", "mul"], eqns=[["Nat", "mul", "eq_1"]], on_demand=True,
              unfold=None, unfold_on_demand=False)
    gone = raw("eqns", name=["List", "zipWith"], eqns=[["List", "zipWith", "eq_1"]],
               on_demand=True, unfold=None, unfold_on_demand=False)
    rec = raw("recursive", name=["Nat", "add"])
    # Int.natAbs is not recursive; its eq_def is the library's own (review simp-family-2 B1).
    nat_abs = raw("eqns", name=["Int", "natAbs"],
                  eqns=[["Int", "natAbs", "eq_1"], ["Int", "natAbs", "eq_2"]], on_demand=False,
                  unfold=["Int", "natAbs", "eq_def"], unfold_on_demand=False)
    # Pinned Lean's own left-out records (a realization that threw, review L4): kept once when
    # the export has the name (Nat.mul: also left out by the finisher), dropped when not.
    threw = [raw("eqns_left_out", name=["Nat", "mul"]), raw("eqns_left_out", name=["Nat", "pred"]),
             raw("eqns_left_out", name=["List", "zipWith"])]
    out = [line for _, line in es.eqn_records([rec, eqns, mul, gone, nat_abs] + threw, decls)]
    want = [ee.text({"recursive": rec[1]}), ee.text({"eqns": nat_abs[1]}), ee.text({"eqns": eqns[1]}),
            ee.text({"eqns_left_out": {"name": ["Nat", "mul"]}}),
            ee.text({"eqns_left_out": {"name": ["Nat", "pred"]}})]
    if out != want:
        fail(f"eqn_records: {out}")
    # The moves (2026-12-04): kept when the export has every moved constant, a brought one it
    # lacks dropped; a moved one it lacks leaves the record without them (not known).
    lacks = ["_private", "LeanForthEqns", 0, "Nat", "add", "match_1", "eq_1"]
    moves = dict(eqns_moves=[["Nat", "add", "eq_def"]], eqns_brings=[lacks],
                 unfold_moves=[["Nat", "add", "eq_def"]], unfold_brings=[])
    kept = es.eqn_records([("eqns", dict(eqns[1], **moves))], decls)
    if kept != [(1, ee.text({"eqns": dict(eqns[1], **dict(moves, eqns_brings=[]))}))]:
        fail(f"eqn_records, moves: {kept}")
    unknown = es.eqn_records([("eqns", dict(eqns[1], **dict(moves, unfold_moves=[lacks])))], decls)
    if unknown != [(1, ee.text({"eqns": eqns[1]}))]:
        fail(f"eqn_records, moves not known: {unknown}")
    # No equations and no eq_def (getEqnsFor?'s `some #[]`): kept with its moves; without them
    # (a moved constant the export lacks, or none written) left out, never a record the
    # reader refuses (second re-check M1).
    pempty = json.loads(next(r for r in OWN if '"name":["PEmpty","elim"]' in r))["eqns"]
    left = [(2, ee.text({"eqns_left_out": {"name": ["PEmpty", "elim"]}}))]
    for body, want in ((pempty, [(1, ee.text({"eqns": pempty}))]),
                       (dict(pempty, eqns_moves=[lacks]), left),
                       ({k: v for k, v in pempty.items() if k not in es.MOVES}, left)):
        got = es.eqn_records([("eqns", body)], decls)
        if got != want:
            fail(f"eqn_records, no equations: {got}")
    for records, why in (([rec, raw("eqns", name=["Nat", "add"], eqns=[["Nat", "add"]], on_demand=True,
                                    unfold=None, unfold_on_demand=False)], "no theorem"),
                         ([("eqns", dict(nat_abs[1], unfold=["Int", "natAbs"]))], "no theorem")):
        try:
            es.eqn_records(records, decls)
        except ee.ElabError as error:
            if why not in str(error):
                fail(f"eqn_records refused for another reason: {error}")
        else:
            fail(f"eqn_records took {records}")
    split_cases()


def split_cases():
    """export_simp.split: an eqns record with all four moves members or none; three of the
    four refused (second re-check L1)."""
    line = json.loads(E_ADD)
    three = {"eqns": {k: v for k, v in line["eqns"].items() if k != es.MOVES[2]}}
    with tempfile.TemporaryDirectory() as tmp:
        raw_file = Path(tmp) / "raw.ndjson"
        for body, ok in ((line, True), (json.loads(no_moves(E_ADD)), True), (three, False)):
            raw_file.write_text(LINES[0] + "\n" + ee.text(body) + "\n", encoding="utf-8")
            try:
                taken = es.split(raw_file)[1] == [("eqns", body["eqns"])]
            except ee.ElabError as error:
                if "not a eqns record" not in str(error):
                    fail(f"split refused for another reason: {error}")
                taken = False
            if taken != ok:
                fail(f"split {'refused' if ok else 'took'} {sorted(body['eqns'])}")


UNFOLD_TEST = ROOT / "tests/front/tactics/simp-unfold/test.fs"
OPENED = re.compile(r'T\{ s" (tests/front/[^"]+\.elab\.ndjson)" elab-open ')
MOVES = re.compile(r'T\{ ((?:s" [^"]+" [EU]-call )+)moves -> 0((?: -?\d+)+) \}T')
CALL = re.compile(r's" ([^"]+)" ([EU])-call')
# The moves lines simp-unfold/test.fs holds (a line the patterns miss is not compared).
MEASURED = 8


def measured():
    """simp-unfold/test.fs's moves lines: (data, [(name, call)], [move or -1, ...])."""
    data, found = None, []
    for line in UNFOLD_TEST.read_text(encoding="utf-8").splitlines():
        opened, moves = OPENED.match(line), MOVES.match(line)
        if opened:
            data = opened.group(1)
        elif moves:
            found.append((data, CALL.findall(moves.group(1)), [int(n) for n in moves.group(2).split()]))
    return found


def modelled(data, calls):
    """check_eqn_moves.py's model of the same calls in turn: each call's move, -1 once the
    counter is not known, any other reason it makes no claim as given."""
    eqns, left = cem.records(ROOT / data)
    sequence = [(cem.key(name.split(".")), which) for name, which in calls]
    out, before = [], 0
    for k in range(1, len(sequence) + 1):
        got = cem.model(eqns, left, sequence[:k])
        if got == "not known":
            out.append(-1)
        elif isinstance(got, str):
            out.append(got)
        else:
            out.append(got - before)
            before = got
    return out


def tie_cases():
    found = measured()
    if len(found) != MEASURED:
        fail(f"simp-unfold/test.fs: {len(found)} moves lines read, {MEASURED} expected")
    for data, calls, moves in found:
        got = modelled(data, calls)
        if got != moves:
            fail(f"check_eqn_moves.py's model of {calls} over {data}: {got}, eqns.fs {moves}")
    return len(found)


def main(argv):
    fixtures("--write-fixtures" in argv)
    finisher_cases()
    tied = tie_cases()
    print(f"equation data (format 4.2): all tests passed ({len(CASES)} fixtures, "
          f"{len(WHOLE)} whole files, 8 finisher cases, 3 split cases, {tied} sequences of "
          f"eqns.fs's moves as check_eqn_moves.py models them)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
