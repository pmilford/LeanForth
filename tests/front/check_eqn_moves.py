#!/usr/bin/env python3
"""The helper-counter sweep of the equation data (review simp-family-2 re-check R1, plan row
9.4.8z19; docs/programming/ELABORATION_DATA.md, "The moves").

For every Init definition a user can name, pinned Lean's counter moves of the calls
getEqnsFor? (E, simp [f]) and getUnfoldEqnFor? (U, unfold f), alone and in turn (UE, EU, EE),
and for every pair of calls on two definitions where the data says the first brings a
constant the second moves, each sequence from a fresh environment, as
tests/front/eqn-moves.lean measures them, against what src/front/eqns.fs makes of the
format-4.2 data DATA for the same sequence:

  * a record with its moves: each call moves the counter once for each of its moves not on
    the branch and puts them and its brings on the branch (eqs-eqns-moved, eqs-unfold-moved,
    lf-aux-realized, lf-aux-brought);
  * a record without them: a call whose result the library holds moves nothing; one realized
    on demand leaves the counter not known (lf-aux-unsure): MARKED, no claim;
  * a getEqnsFor? of no equations (some #[]): simp answers unsupported (eqs-empty?): MARKED;
  * an eqns_left_out record: both calls unsupported: MARKED;
  * no record: neither call realizes anything (0).

A definition the export lacks (an unsafe or partial definition's, which leanexport leaves out)
is no definition a LeanForth text can name: skipped, and counted. Every other difference is
UNMARKED, and the sweep fails on any.
Usage: python3 tests/front/check_eqn_moves.py DATA EXPORT [MOVES]
  DATA   the format-4.2 data of Init's equation layer (scripts/export-elab.sh with
         ELAB_FORMAT=4.2)
  EXPORT the export it was written for (scripts/export-eqns.sh)
  MOVES  eqn-moves.lean's output; without it, pinned Lean (LEAN, scripts/lean_pin.py) runs it
         (about 25 s)"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import export_elab as ee  # noqa: E402

SEQUENCES = ("E", "U", "UE", "EU", "EE")


def key(name):
    return json.dumps(name)


def records(path):
    """The eqns records by name, and the names left out."""
    eqns, left = {}, set()
    with open(path, encoding="utf-8") as data:
        for line in data:
            if line.startswith('{"eqns":'):
                rec = json.loads(line)["eqns"]
                eqns[key(rec["name"])] = rec
            elif line.startswith('{"eqns_left_out":'):
                left.add(key(json.loads(line)["eqns_left_out"]["name"]))
    return eqns, left


def call(rec, which):
    """One call's (moves, brings), or a reason it makes no claim."""
    prefix, flag = ("eqns", "on_demand") if which == "E" else ("unfold", "unfold_on_demand")
    if which == "E" and "eqns_moves" in rec and not rec["eqns"]:
        return "unsupported: no equations"
    if prefix + "_moves" in rec:
        return [key(n) for n in rec[prefix + "_moves"]], [key(n) for n in rec[prefix + "_brings"]]
    return "not known" if rec[flag] else ([], [])


def model(eqns, left, sequence):
    """eqns.fs's counter for a sequence of (name, call), or why it makes no claim."""
    branch, count = set(), 0
    for name, which in sequence:
        if name in left:
            return "unsupported: left out"
        got = call(eqns[name], which) if name in eqns else ([], [])
        if isinstance(got, str):
            return got
        moves, brings = got
        for moved in moves:
            if moved not in branch:
                branch.add(moved)
                count += 1
        branch.update(brings)
    return count


def crossings(eqns):
    """Every pair of calls on two definitions where the first brings a constant the second
    moves: [[NAME, "E" or "U"], [NAME2, "E" or "U"]]."""
    movers = {}
    for name, rec in eqns.items():
        for which, member in (("E", "eqns_moves"), ("U", "unfold_moves")):
            for moved in map(key, rec.get(member, [])):
                movers.setdefault(moved, set()).add((name, which))
    pairs = set()
    for name, rec in eqns.items():
        for which, member in (("E", "eqns_brings"), ("U", "unfold_brings")):
            for brought in map(key, rec.get(member, [])):
                pairs.update(((name, which), mover) for mover in movers.get(brought, ())
                             if mover[0] != name)
    return [[[json.loads(n), w] for n, w in pair] for pair in sorted(pairs)]


def lean_moves(sequences):
    lean = subprocess.run([sys.executable, str(ROOT / "scripts/lean_pin.py"), "pinned"],
                          check=True, capture_output=True, text=True).stdout.strip()
    prefix = subprocess.run([lean, "--print-prefix"], check=True, capture_output=True,
                            text=True).stdout.strip()
    env = dict(os.environ, PATH=f"{prefix}/bin:{os.environ.get('PATH', '')}")
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson") as seqs:
        seqs.writelines(json.dumps({"seq": s}) + "\n" for s in sequences)
        seqs.flush()
        return subprocess.run([lean, "-DwarningAsError=true", "--run",
                               str(ROOT / "tests/front/eqn-moves.lean"), seqs.name],
                              check=True, capture_output=True, text=True,
                              env=env).stdout.splitlines()


def runs(lines, decls):
    """Each measured sequence: (label, [(name, call)], pinned Lean's moves); a definition the
    export lacks skipped (counted)."""
    out, absent = [], 0
    for line in lines:
        got = json.loads(line)
        if "seq" in got:
            seq = [(key(n), w) for n, w in got["seq"]]
            out.append(("then".join(f" {'.'.join(map(str, n))} {w} " for n, w in got["seq"]),
                        seq, got["moved"]))
        elif ee.name_of(got["name"]) not in decls:
            absent += 1
        else:
            name = key(got["name"])
            out += [(f"{'.'.join(map(str, got['name']))} {s}", [(name, w) for w in s], got[s])
                    for s in SEQUENCES]
    return out, absent


def main(argv):
    if len(argv) not in (2, 3):
        print(__doc__.split("Usage:")[1], file=sys.stderr)
        return 2
    eqns, left = records(argv[0])
    decls = ee.export_decls(argv[1])[0]
    pairs = crossings(eqns)
    lines = open(argv[2], encoding="utf-8").read().splitlines() if len(argv) == 3 \
        else lean_moves(pairs)
    measured, absent = runs(lines, decls)
    same, marked, unmarked = 0, {}, []
    for label, sequence, lean in measured:
        claim = model(eqns, left, sequence)
        if claim == lean:
            same += 1
        elif isinstance(claim, str):
            marked[claim] = marked.get(claim, 0) + 1
        else:
            unmarked.append((label, claim, lean))
    crossed = sum(1 for _, s, _ in measured if len({n for n, _ in s}) > 1)
    print(f"eqn moves: {len(lines) - crossed} definitions ({absent} not in the export, skipped), "
          f"{len(measured)} sequences ({crossed} across two definitions, of {len(pairs)} "
          f"in the data): {same} the same, {sum(marked.values())} marked ("
          + ", ".join(f"{n} {why}" for why, n in sorted(marked.items())) + f"), "
          f"{len(unmarked)} unmarked differences")
    for label, claim, lean in unmarked[:20]:
        print(f"  {label.strip()}: LeanForth {claim}, pinned Lean {lean}")
    return 1 if unmarked or not measured else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
