#!/usr/bin/env python3
"""Format 4.5's protected tags, aliases and binder names (converter batch 1e; docs/programming/
ELABORATION_DATA.md, "Format 4.5: protected names, aliases and binder names"), two parts:

1. The fixtures of tests/front/name-data/ (read by tests/front/name-data.fs, the reader's unit
   tests): tests/front/whnf-slice.elab.ndjson's records under a format-4.5 header for the same
   export, with protected and subobject tags, alias records and binder_names records. Good
   ones: a protected tag on Nat.add and on the inductive Nat.le, a subobject tag on Nat.add, an
   alias min of Nat.succ (a dotted target), an alias Foo.x whose name no declaration has,
   Lean's names for Nat.succ_le_succ's three binders (one hygienic, one anonymous); none;
   Fin.val tagged subobject (tests/convert/library.fs: dot notation on a structure with a
   parent).
   Damaged ones the reader refuses: a member missing or added (10); a name part that is
   neither text nor number (10, in an alias and in binder names); an alias's unknown target
   and a protected tag's unknown name (12); binder names of a definition (14); a subobject tag on a type (14); two records of one theorem (55); another number of
   names than leading binders (37); and in a format-4.4 file the protected and subobject tags
   (10) and the alias kind (11). --write-fixtures writes them; without it, each must be as written
   here.
2. The finisher (scripts/export_simp.py's name_tags, alias_records and
   binder_name_records) on the slice's export: a protected constant or subobject projection the
   export lacks dropped, the others sorted tag records, the protected ones first; an alias
   kept, one whose target the export lacks refused; binder names of a theorem the export lacks dropped, of a definition or of another count
   refused.
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import export_elab as ee  # noqa: E402
import export_simp as es  # noqa: E402

EXPORT = ROOT / "tests/front/whnf-slice.ndjson"
DATA = ROOT / "tests/front/whnf-slice.elab.ndjson"
FIXTURES = ROOT / "tests/front/name-data"
LINES = DATA.read_text(encoding="utf-8").split("\n")
HEAD = json.loads(LINES[0])["elab_data"]
BODY = LINES[1:-1]
# Every kind a format-4.5 header counts beyond format 3.2's, in their levels' order.
ADDED = ["congr", "realized", "simp_set", "simp_lemma", "simp_left_out", "simp_unfold",
         "simproc", "recursive", "eqns", "eqns_left_out", "match_eqns", "ext", "backward_defeq",
         es.MERGED, es.REFL]
LEVELS = {"4.4": ADDED, "4.5": ADDED + [es.ALIAS, es.BINDER_NAMES]}
SUCC_LE = ["Nat", "succ_le_succ"]


def protected(name, kind=es.PROTECTED):
    return {"tag": {"name": list(name), "tag": kind}}


def alias(name, aim, **change):
    body = {"name": list(name), "target": list(aim)}
    body.update(change)
    return {es.ALIAS: {k: v for k, v in body.items() if v is not None}}


def binders(name=SUCC_LE, names=(["n"], ["m", "_@", "Init", "_hyg", 7], []), **change):
    body = {"name": list(name), "names": [list(n) for n in names]}
    body.update(change)
    return {es.BINDER_NAMES: {k: v for k, v in body.items() if v is not None}}


def assemble(records, version="4.5"):
    """The slice's records and these under a header of version for the slice's export."""
    added = [ee.text(r) for r in records]
    body = "".join(line + "\n" for line in BODY + added)
    counts = dict(HEAD["records"])
    counts.update({k: 0 for k in LEVELS[version]})
    for r in records:   # a kind of a later level than version's is not counted
        (kind, _), = r.items()
        if kind in counts:
            counts[kind] += 1
    head = dict(HEAD, format_version=version, records=counts,
                records_sha256=hashlib.sha256(body.encode()).hexdigest())
    return ee.text({"elab_data": head}) + "\n" + body


GOOD = [protected(("Nat", "add")), protected(("Nat", "le")), alias(("min",), ("Nat", "succ")),
        alias(("Foo", "x"), ("Nat", "add")), binders(), protected(("Nat", "add"), es.SUBOBJECT)]
CASES = {
    "good": GOOD,
    "none": [],
    "missing": [alias(("min",), ("Nat", "succ"), target=None)],
    "extra": [binders(more=1)],
    "part": [alias(("min",), ("Nat", True))],
    "unknown": [alias(("min",), ("Nat", "no_such"))],
    "def-names": [binders(("Nat", "add"), names=(["n"], ["m"]))],
    "twice": [binders(), binders()],
    "count": [binders(names=(["n"], ["m"]))],
    "subobject-type": [protected(("Nat", "le"), es.SUBOBJECT)],
    "tag-unknown": [protected(("Nat", "zork"))],
    "names-part": [binders(names=(["n"], ["m", True], []))],
    "parent": [protected(("Fin", "val"), es.SUBOBJECT)],
}
VERSIONS = {"protected-in-4.4": ([protected(("Nat", "add"))], "4.4"),
            "alias-in-4.4": ([alias(("min",), ("Nat", "succ"))], "4.4"),
            "subobject-in-4.4": ([protected(("Nat", "add"), es.SUBOBJECT)], "4.4")}


def fail(message):
    print(f"test_name_data.py: FAIL: {message}", file=sys.stderr)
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


def refused(call, *args):
    try:
        call(*args)
    except ee.ElabError as error:
        return str(error)
    return None


def finisher_cases():
    decls, _, pis = ee.export_decls(EXPORT)
    mine = [(es.SUBOBJECT, {"name": ["Nat", "succ"]}), (es.PROTECTED, {"name": ["Nat", "add"]}),
            (es.PROTECTED, {"name": ["Nat", "zork"]}), (es.PROTECTED, {"name": ["Nat", "le"]}),
            (es.SUBOBJECT, {"name": ["Nat", "zork"]})]
    if es.name_tags(mine, decls) != [protected(("Nat", "add")), protected(("Nat", "le")),
                                     protected(("Nat", "succ"), es.SUBOBJECT)]:
        fail("name_tags: not the export's constants as sorted tag records, protected first")
    kept = es.alias_records([(es.ALIAS, {"name": ["min"], "target": ["Nat", "succ"]})], decls)
    if kept != [{"name": ["min"], "target": ["Nat", "succ"]}]:
        fail("alias_records: an alias of the export's constant not kept")
    lacks = [(es.ALIAS, {"name": ["min"], "target": ["Nat", "zork"]})]
    if "a target the export lacks" not in (refused(es.alias_records, lacks, decls) or ""):
        fail("alias_records: a target the export lacks not refused")
    body = binders()[es.BINDER_NAMES]
    gone = dict(body, name=["Nat", "zork"])
    if es.binder_name_records([(es.BINDER_NAMES, body), (es.BINDER_NAMES, gone)],
                              decls, pis) != [body]:
        fail("binder_name_records: not the export's theorem alone")
    for bad, why in ((dict(body, name=["Nat", "add"]), "no theorem's names"),
                     (dict(body, names=[["n"]]), "not one a leading binder")):
        if why not in (refused(es.binder_name_records, [(es.BINDER_NAMES, bad)], decls, pis)
                       or ""):
            fail(f"binder_name_records: {bad} not refused ({why})")
    return 6


def main(argv):
    n = fixtures("--write-fixtures" in argv)
    m = finisher_cases()
    print(f"test_name_data.py: {n} fixtures as written, {m} finisher cases: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
