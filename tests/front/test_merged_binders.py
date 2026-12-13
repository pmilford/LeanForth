#!/usr/bin/env python3
"""Format 4.3's merged-binder list (simp batch 8, task B2; docs/programming/
ELABORATION_DATA.md, "Format 4.3: the merged binders"), two parts:

1. The fixtures of tests/front/merged-binders/ (read by tests/front/merged-binders.fs, the
   reader's unit tests), each a header and merged_binders records for the export of
   tests/front/binder-merge.lean: good ones (one record, two records, an empty list, none, a
   list not complete, one of another expression count, two nodes a tier may number out of
   order, one of the export's count plus one) and damaged ones the reader refuses
   (error 54: records disagreeing on exprs or complete, nodes not ascending, repeated, beyond
   exprs or no lambda or Pi; error 10: members missing, extra or of another shape; error 19: a
   node beyond 32 bits; error 11: the kind in a format-4.2 file); and an export that repeats
   an expression (repeats.ndjson, the fixture's export with export expression 506 a constant
   it already wrote, and its manifest) with lists of its 507 expressions and of 506.
   --write-fixtures writes them; without it, each must be as written here.
2. The finisher's check (scripts/export_simp.py's merged_records) on the fixture's export:
   the generator's list kept; refused (nothing written) without a record, with records that
   disagree, another expression count or digest, nodes not ascending or no pi or lambda, and a
   list that misses a node whose binder kinds a binder_kinds record gives otherwise (480,
   BK.expl's type; 487, BK.takesImpl's domain).
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import export_elab as ee  # noqa: E402
import export_simp as es  # noqa: E402

EXPORT = ROOT / "tests/front/binder-merge.ndjson"
MANIFEST = ROOT / "tests/front/binder-merge.ndjson.manifest.json"
DATA = ROOT / "tests/front/binder-merge.elab.ndjson"
FIXTURES = ROOT / "tests/front/merged-binders"
LINES = DATA.read_text(encoding="utf-8").split("\n")
HEAD = json.loads(LINES[0])["elab_data"]
LIST = json.loads(LINES[-2])["merged_binders"]
KINDS = [r for r in LINES if r.startswith('{"binder_kinds":')]
NOT_BINDER = 0   # export node 0: no lambda or Pi


def record(**change):
    return {"merged_binders": dict(LIST, **change)}


def assemble(records, version="4.3", export=None):
    """A file of these records (objects or texts) for the fixture's export, or for the
    export whose SHA-256 is export."""
    body = "".join((r if isinstance(r, str) else ee.text(r)) + "\n" for r in records)
    counts = {k: 0 for k in HEAD["records"]}
    counts[es.MERGED] = len(records)
    if version != "4.3":
        del counts[es.MERGED]
    head = dict(HEAD, format_version=version, records=counts,
                records_sha256=hashlib.sha256(body.encode()).hexdigest())
    if export:
        head["export_sha256"] = export
    return ee.text({"elab_data": head}) + "\n" + body


def member(**change):
    """The record with members changed, None removing one."""
    body = {k: v for k, v in dict(LIST, **change).items() if v is not None}
    return {"merged_binders": body}


CASES = {
    "good": [record()],
    "two": [record(nodes=[480]), record(nodes=[484, 487])],
    # The first record's digest decides whether the list is in force; with it in force, a later
    # one that differs is refused (54; batch 10, review L4).
    "two-digests": [record(nodes=[480]), record(nodes=[484, 487], digest=LIST["digest"] + 1)],
    # Not in force (another expression count): a later digest is not compared.
    "two-digests-off": [record(nodes=[480], exprs=LIST["exprs"] - 1),
                        record(nodes=[484, 487], exprs=LIST["exprs"] - 1, digest=LIST["digest"] + 1)],
    "empty": [record(nodes=[])],
    "none": [],
    "incomplete": [record(complete=False)],
    "other-exprs": [record(exprs=LIST["exprs"] - 1)],
    "exprs-differ": [record(nodes=[480]), record(nodes=[484], exprs=LIST["exprs"] - 1)],
    "complete-differ": [record(nodes=[480]), record(nodes=[484], complete=False)],
    "descending": [record(nodes=[484, 480])],
    # Of another expression count: the stage's map unused, the order still checked.
    "descending-unmapped": [record(nodes=[484, 480], exprs=LIST["exprs"] - 1)],
    "repeated": [record(nodes=[480, 484]), record(nodes=[484, 487])],
    "beyond": [record(nodes=[480, LIST["exprs"]])],
    "not-binder": [record(nodes=[NOT_BINDER, 480])],
    "not-array": [record(nodes=480)],
    "not-number": [record(nodes=["480"])],
    "wide": [record(nodes=[2 ** 32])],
    "exprs-text": [record(exprs=str(LIST["exprs"]))],
    "complete-number": [record(complete=1)],
    "digest-text": [record(digest=str(LIST["digest"]))],
    "digest-negative": [record(digest=-1)],
    "missing": [member(complete=None)],
    "extra": [member(more=1)],
    # Nodes 2 and 4 (Nat → Nat, Nat → Sort u): read on a fresh stage; refused
    # (error 54) on one whose tier held node 4 before node 2 when the export was read.
    "crossed": [record(nodes=[2, 4])],
    # One more than the export's count: read on a tier that holds one more expression.
    "more-exprs": [record(nodes=[], exprs=LIST["exprs"] + 1)],
}
VERSIONS = {"in-4.2": ([record()], "4.2")}


# Export expression 506, a constant the export wrote before (Nat): hash-consing merges the two.
REPEAT = '{"const":{"name":1,"us":[]},"ie":506}'


# Batch 10: a let (506), then a Pi over it (507, implicit), a string literal (508, its code
# tag-str's: review of batch 10, L2) and a lambda over the let (509); in the tier the let spans
# two numbers, so 507 is the tier's 508, 508 its 509 and 509 its 510, the export's count.
LETS = ['{"ie":506,"letE":{"body":5,"name":4,"nondep":false,"type":1,"value":1}}',
        '{"forallE":{"binderInfo":"implicit","body":1,"name":4,"type":506},"ie":507}',
        '{"ie":508,"strVal":"lf"}',
        '{"ie":509,"lam":{"binderInfo":"default","body":5,"name":4,"type":506}}']


def extended(name, added):
    """[(file name, text)] of the fixture's export with the expression lines added before its
    last record and its manifest; the export's SHA-256; its nodes' digest."""
    lines = EXPORT.read_text(encoding="utf-8").split("\n")
    lines[len(lines) - 2:len(lines) - 2] = added
    text = "\n".join(lines)
    digest = hashlib.sha256(text.encode()).hexdigest()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    manifest.update(bytes=len(text.encode()), lines=manifest["lines"] + len(added), sha256=digest)
    tags = {code: tag.decode() for tag, code in es.CODE_TAGS.items()}
    for line in added:
        manifest["records"]["expr." + tags[es.node_code(line.encode())[1] & ~3]] += 1
    codes = [es.node_code(line.encode())[1] for line in lines if '"ie":' in line]
    return [(f"{name}.ndjson", text),
            (f"{name}.ndjson.manifest.json", json.dumps(manifest, indent=2, sort_keys=True) + "\n")
            ], digest, es.codes_digest(codes)


def repeats():
    """[(file name, text)]: the fixture's export with REPEAT before its last record, its
    manifest, and lists for it of its 507 expressions and of 506, their nodes []; the export
    with LETS, its manifest, and lists for it: the fixture's nodes and 507, of the right
    digest, of another, and of the right one plus 2^64."""
    texts, sha, _ = extended("repeats", [REPEAT])
    exprs = LIST["exprs"] + 1
    texts += [(f"repeats-{exprs}.elab.ndjson", assemble([record(nodes=[], exprs=exprs)], export=sha)),
              (f"repeats-{exprs - 1}.elab.ndjson", assemble([record(nodes=[])], export=sha))]
    lets, sha, digest = extended("lets", LETS)
    nodes = LIST["nodes"] + [507]
    for name, d in (("lets", digest), ("lets-digest", digest ^ 1), ("lets-wide", digest + 2 ** 64)):
        body = record(nodes=nodes, exprs=LIST["exprs"] + len(LETS), digest=d)
        lets.append((f"{name}.elab.ndjson", assemble([body], export=sha)))
    return texts + lets


def fail(message):
    print(f"test_merged_binders.py: FAIL: {message}", file=sys.stderr)
    sys.exit(1)


def fixtures(write):
    FIXTURES.mkdir(exist_ok=True)
    texts = [(f"{n}.elab.ndjson", assemble(r)) for n, r in CASES.items()]
    texts += [(f"{n}.elab.ndjson", assemble(r, v)) for n, (r, v) in VERSIONS.items()]
    texts += repeats()
    for name, data in texts:
        path = FIXTURES / name
        if write:
            path.write_text(data, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != data:
            fail(f"{path.relative_to(ROOT)} is not as this file writes it (--write-fixtures)")
    return len(texts)


def finished(bodies, kinds=KINDS):
    """merged_records on these bodies, or the ElabError's text."""
    rest = ("\n".join(["{}"] + kinds) + "\n").encode()
    try:
        return es.merged_records([(es.MERGED, b) for b in bodies], EXPORT, rest)
    except ee.ElabError as error:
        return str(error)


def finisher_cases():
    if finished([LIST]) != [(es.MERGED, LIST)]:
        fail("the generator's list not kept")
    two = [dict(LIST, nodes=[480]), dict(LIST, nodes=[484, 487])]
    if finished(two) != [(es.MERGED, b) for b in two]:
        fail("two records not kept")
    refused = {
        "no record": [],
        "disagreeing records": [dict(LIST, nodes=[480]), dict(LIST, nodes=[484, 487], complete=False)],
        "another count": [dict(LIST, exprs=LIST["exprs"] - 1)],
        "another digest": [dict(LIST, digest=LIST["digest"] + 1)],
        "not ascending": [dict(LIST, nodes=[484, 480, 487])],
        "no pi or lambda": [dict(LIST, nodes=[NOT_BINDER, 480, 484, 487])],
        "480 missed": [dict(LIST, nodes=[484, 487])],
        "487 missed": [dict(LIST, nodes=[480, 484])],
    }
    for what, bodies in refused.items():
        if not isinstance(finished(bodies), str):
            fail(f"the finisher kept a list with {what}")
    if "480" not in finished([dict(LIST, nodes=[484, 487])]):
        fail("a missed node not named")
    if not isinstance(finished([dict(LIST, nodes=[484, 487])], kinds=[]), list):
        fail("a list with no binder_kinds record to miss refused")
    return len(refused) + 3


def main(argv):
    written = fixtures("--write-fixtures" in argv)
    cases = finisher_cases()
    print(f"merged-binder list (format 4.3): all tests passed ({written} fixtures, "
          f"{cases} finisher cases)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
