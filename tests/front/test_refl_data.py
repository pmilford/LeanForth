#!/usr/bin/env python3
"""Format 4.4's @[refl] lemmas and coe_decl tags (batch 12, item S1; docs/programming/
ELABORATION_DATA.md, "Format 4.4: the refl lemmas and coe_decl"), two parts:

1. The fixtures of tests/front/refl-data/ (read by tests/front/refl-data.fs, the reader's unit
   tests): tests/front/whnf-slice.elab.ndjson's records under a format-4.4 header for the same
   export, with refl records and coe_decl tags. The slice has no @[refl] lemma of Init's (no
   Iff.refl), so the good ones stand in for Mathlib's le_refl: Nat.le_refl under the keys
   pinned Lean's DiscrTree.mkPath gives `@LE.le Nat instLENat` ([LE.le/2, Nat, star]). Good
   ones: one lemma and a coe_decl tag on id; none; two lemmas of one root ranked 0 and 1.
   Damaged ones the reader refuses: a member missing or added, or of another type (10); keys
   that are not one term (30); an unknown name (12); a rank beyond 32 bits (19); a coe_decl tag
   on a theorem (14); the refl kind (11) and the coe_decl tag (10) in a format-4.3 file; and
   ones refused at the first query of their root (invalid): two lemmas of one rank, a gap.
   --write-fixtures writes them; without it, each must be as written here.
2. The finisher (scripts/export_simp.py's refl_records and coe_tags) on the slice's export: a
   lemma kept; a lemma whose root key the export lacks left out with its root; a kept root's
   lemma or key the export lacks refused, and ranks with a gap or a repeat refused; a coe_decl
   constant the export lacks dropped, the others written as sorted tag records.
3. With --check (make test-elab-data-e2e): rfl through bin/leanforth check on the slice
   (r_lt.lf, r_le.lf beside the fixtures): Lean's error 529 on a < a with format-4.4 data, 93
   with the slice's own format-3.2 data, 93 on a ≤ a whose relation has a lemma.
"""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import export_elab as ee  # noqa: E402
import export_simp as es  # noqa: E402

EXPORT = ROOT / "tests/front/whnf-slice.ndjson"
DATA = ROOT / "tests/front/whnf-slice.elab.ndjson"
FIXTURES = ROOT / "tests/front/refl-data"
LINES = DATA.read_text(encoding="utf-8").split("\n")
HEAD = json.loads(LINES[0])["elab_data"]
BODY = LINES[1:-1]
# Every kind a format-4.4 header counts beyond format 3.2's: the kinds the modules add, in
# their levels' order (simp-data.fs, simp-set-data.fs, eqn-data.fs, merged-binders.fs, refl).
ADDED = ["congr", "realized", "simp_set", "simp_lemma", "simp_left_out", "simp_unfold",
         "simproc", "recursive", "eqns", "eqns_left_out", "match_eqns", "ext", "backward_defeq",
         es.MERGED]
LE_KEYS = [{"arity": 2, "const": ["LE", "le"]}, {"arity": 0, "const": ["Nat"]}, "star"]


def refl(name=("Nat", "le_refl"), keys=None, rank=0, **change):
    body = {"keys": LE_KEYS if keys is None else keys, "name": list(name), "rank": rank}
    body.update(change)
    return {es.REFL: {k: v for k, v in body.items() if v is not None}}


def coe(name):
    return {"tag": {"name": list(name), "tag": es.COE_DECL}}


def assemble(records, version="4.4"):
    """The slice's records and these under a header of version for the slice's export."""
    added = [ee.text(r) for r in records]
    body = "".join(line + "\n" for line in BODY + added)
    counts = dict(HEAD["records"])
    levels = {"4.3": ADDED, "4.4": ADDED + [es.REFL]}[version]
    counts.update({k: 0 for k in levels})
    for r in records:   # a kind of a later level than version's is not counted
        (kind, _), = r.items()
        if kind in counts:
            counts[kind] += 1
    head = dict(HEAD, format_version=version, records=counts,
                records_sha256=hashlib.sha256(body.encode()).hexdigest())
    return ee.text({"elab_data": head}) + "\n" + body


CASES = {
    "good": [refl(), coe(("id",))],
    "none": [],
    "two": [refl(), refl(("Nat", "le_succ_of_le"), rank=1)],
    "missing": [refl(rank=None)],
    "extra": [refl(more=1)],
    "rank-text": [refl(rank="0")],
    "keys-short": [refl(keys=LE_KEYS[:2])],
    "unknown": [refl(("Nat", "no_such_lemma"))],
    "wide": [refl(rank=2 ** 32)],
    "coe-thm": [coe(("Nat", "le_refl"))],
    "same-rank": [refl(), refl(("Nat", "le_succ_of_le"))],
    "gap": [refl(rank=1)],
}
VERSIONS = {"refl-in-4.3": ([refl()], "4.3"), "coe-in-4.3": ([coe(("id",))], "4.3")}


def fail(message):
    print(f"test_refl_data.py: FAIL: {message}", file=sys.stderr)
    sys.exit(1)


def fixtures(write):
    FIXTURES.mkdir(exist_ok=True)
    texts = [(f"{n}.elab.ndjson", assemble(r)) for n, r in CASES.items()]
    texts += [(f"{n}.elab.ndjson", assemble(r, v)) for n, (r, v) in VERSIONS.items()]
    for name, data in texts:
        path = FIXTURES / name
        if write:
            path.write_text(data, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != data:
            fail(f"{path.relative_to(ROOT)} is not as this file writes it (--write-fixtures)")
    return len(texts)


def finished(bodies):
    """refl_records on these bodies, or the ElabError's text."""
    decls = ee.export_decls(EXPORT)[0]
    try:
        return es.refl_records([(es.REFL, b) for b in bodies], decls)
    except ee.ElabError as error:
        return str(error)


def finisher_cases():
    body = refl()[es.REFL]
    if finished([body]) != [body]:
        fail("a lemma of the export not kept")
    foreign = dict(body, keys=[{"arity": 1, "const": ["List", "Perm"]}, "star"],
                   name=["List", "Perm", "refl"])
    if finished([body, foreign]) != [body]:
        fail("a lemma of a relation the export lacks not left out")
    refused = {
        "a lemma the export lacks": [dict(body, name=["Nat", "no_such_lemma"])],
        "a key the export lacks": [dict(body, keys=[LE_KEYS[0], {"arity": 0, "const": ["Foo"]},
                                                    "star"])],
        "a gap": [dict(body, rank=1)],
        "a repeated rank": [body, dict(body, name=["Nat", "le_succ_of_le"])],
        "keys that are not one term": [dict(body, keys=LE_KEYS[:2])],
    }
    for what, bodies in refused.items():
        if not isinstance(finished(bodies), str):
            fail(f"the finisher kept the lemmas with {what}")
    decls = ee.export_decls(EXPORT)[0]
    raw = [(es.COE_DECL, {"name": ["id"]}), (es.COE_DECL, {"name": ["Coe", "coe"]}),
           (es.COE_DECL, {"name": ["Nat", "add"]}), (es.REFL, body)]
    if es.coe_tags(raw, decls) != [coe(("Nat", "add")), coe(("id",))]:
        fail("coe_decl tags not those of the export, sorted")
    return len(refused) + 3


NO_LEMMA = ("error 529 at line:col 10:3 (token `by-rfl`): Tactic `rfl` failed: "
            "No `[refl]` lemma registered for relation\n")
# Pinned Lean prints the relation as LT.lt (its delaborator knows LT.lt's parameters);
# LeanForth's printer knows no library constant's parameters, so it shows them with @
# (a printer gap of every message, not of this one). The hint's words and the goal are Lean's.
LT_REST = ("\n\nHint: Add the `[refl]` attribute to reflexivity lemmas for `@LT.lt Nat instLTNat` "
           "to use this tactic\n\na : Nat\n⊢ a < a")


def check(text, data):
    """bin/leanforth check of a text of tests/front/refl-data/ on the slice with data."""
    done = subprocess.run([str(ROOT / "bin/leanforth"), "check", "--env", str(EXPORT),
                           "--elab-data", str(data), str(FIXTURES / text)],
                          stdin=subprocess.DEVNULL, capture_output=True, text=True,
                          timeout=int(os.environ.get("TEST_TIMEOUT", "1800")))
    return done.returncode, done.stdout + done.stderr


def command_cases():
    """3 (--check): rfl through bin/leanforth check. a < a with format-4.4 data: error 529,
    an ordinary failure, with Lean's text; with the slice's format-3.2 data, 93 (no table: never
    "no lemma"); a ≤ a, whose relation has a lemma, 93."""
    good = FIXTURES / "good.elab.ndjson"
    code, out = check("r_lt.lf", good)
    if code != 4 or NO_LEMMA not in out or not out.rstrip().endswith(LT_REST):
        fail(f"rfl on a < a is not Lean's error 529: {code} {out}")
    code, out = check("r_lt.lf", DATA)
    if code != 2 or "error 93 " not in out:
        fail(f"rfl on a < a with format-3.2 data is not 93: {code} {out}")
    code, out = check("r_le.lf", good)
    if code != 2 or "error 93 " not in out:
        fail(f"rfl on a ≤ a with a lemma registered is not 93: {code} {out}")
    return 3


def main(argv):
    written = fixtures("--write-fixtures" in argv)
    cases = finisher_cases()
    commands = command_cases() if "--check" in argv else 0
    print(f"refl lemmas and coe_decl (format 4.4): all tests passed ({written} fixtures, "
          f"{cases} finisher cases, {commands} checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
