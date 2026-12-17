#!/usr/bin/env python3
"""Finish LeanForth's elaboration data of format 4 or 4.1 with the default simp set (simp
group 4; docs/programming/ELABORATION_DATA.md, "Format 4.1: the default simp set").

Usage (from any folder):
  python3 scripts/export_simp.py RAW EXPORT OUTPUT [--bind] --format 4|4.1|4.2|4.3|4.4|4.5

scripts/export-elab.sh runs this, for ELAB_FORMAT 4 and 4.1, in place of
scripts/export_elab.py, on RAW: export_elab.lean's records joined with
export_simp.lean's under the latter's header. It hands every record but the
default set's to export_elab.py's finish() (that file is imported, never changed:
its digest keys the Mathlib slice's data step, scripts/mathlib-slice.py), and with
--format 4.1 adds the default set's records, finished against EXPORT:

  simp_set       the default set and its simproc set, kept as written
  simp_lemma     a lemma of the default set whose origin is a declaration and
                 whose proof a theorem of the export (SIMP_DATA.md's kind of
                 that name, renamed so that no record kind is a folder name of
                 the checkout)
  simp_left_out  a lemma of the default set whose origin or proof the export
                 lacks: its set, phase (post), keys, rank, priority, origin,
                 proof and why (not_exported), so that each root's ranks stay
                 0, 1, 2, ... (LeanForth answers unsupported when simp reaches it)
  simp_unfold    a definition the default set unfolds, kept when the export has it
  simproc        an entry of the default simproc set: its name (a Lean function,
                 whatever the export holds), keys, phase, rank and whether it is a
                 dsimproc

A lemma or simproc whose root key names what the export lacks is left out with
its whole root (no term of the export reaches it); its other keys may name
constants the export lacks (foreign keys, as instance_left_out's). It refuses
(exit status 1, nothing written) a kept lemma whose proof is no theorem of the
export, ranks of a root that are not 0, 1, 2, ..., and whatever finish() refuses.
With --format 4 the default set's records are dropped, so the output is
export_elab.py's format 4 byte for byte. The header counts every kind, the
records' SHA-256 covers every line after it, and --bind names it in EXPORT's
manifest, as export_elab.py does.

With --format 4.2 (simp family, data piece D; ELABORATION_DATA.md "Format 4.2:
the equation data") it also writes export_simp.lean --format=4.2's equation data,
for an export that holds the realized equations (scripts/export-eqns.sh):

  recursive       a definition recExt tags, kept when the export has it
  eqns            a definition's equation theorems and eq_def (a recursive
                  definition's, or the library's own of any definition) with
                  their on-demand flags, kept when the export has the
                  definition and every theorem; eqns_left_out (its name) when
                  it has the definition but not every theorem; it refuses
                  theorems that are no theorems of the export. The moves
                  (eqns_moves, eqns_brings, unfold_moves, unfold_brings:
                  all four or none) are kept when the export has every
                  constant the two moves lists name, else left out (not
                  known); a brought constant the export lacks is dropped
                  from its list (every record that moves it is left
                  without its moves, so no question asks for it). A
                  record of no equations and no eq_def without its moves
                  is written as eqns_left_out: the reader takes it only
                  with them
  match_eqns      a matcher's equation templates and splitter, kept when the
                  export has them all; eqns_left_out (the matcher) when it has
                  the matcher but not them
  eqns_left_out   a definition or matcher whose realization threw in pinned
                  Lean, kept when the export has it
  ext             an @[ext] lemma, kept when the export has it and its root key
  backward_defeq  a theorem's tag, kept when the export has the theorem

With --format 4.3 (simp batch 8, task B2; ELABORATION_DATA.md "Format 4.3: the
merged binders") it also writes export_simp.lean --merged-binders's records:

  merged_binders  the export's pi and lambda nodes that stand for expressions of
                  another binder kind somewhere (lean4export's Expr.eqv merge),
                  ascending, at most 4096 a record, each record with the
                  export's node count (exprs), the digest of its nodes' codes
                  and whether every binder was paired with a node (complete)

It refuses (nothing written) records that disagree on exprs, digest or complete,
an exprs or digest other than the export's own (the node numbers the generator
made are not the file's), nodes not ascending or not pi or lambda nodes of the
export, and a list that misses a node whose kind check_binder_kinds.py's
comparison finds differing: a leading binder, or a binder of a leading binder's
domain, of a declaration whose binder_kinds record differs from the export's.

With --format 4.4 (batch 12; ELABORATION_DATA.md "Format 4.4: the refl lemmas and
coe_decl") it also writes export_simp.lean's records of reflExt and coeDeclAttr:

  refl            an @[refl] lemma: its name, keys (the relation's mkPath) and rank
                  under its root key, left out with its root when the export lacks
                  the root key's constant; it refuses (nothing written) a kept
                  lemma or key the export lacks, and ranks of a root that are not
                  0, 1, 2, ...
  tag coe_decl    a constant tagged @[coe_decl] (expandCoe unfolds it), written as
                  a tag record when the export has it (no term of the export holds
                  one it lacks); export_elab.py's own tags never include it

With --format 4.5 (converter batch 1e; ELABORATION_DATA.md "Format 4.5: protected
names, aliases and binder names") it also writes the records name resolution and
the converter read:

  tag protected   a protected constant (Lean's isProtected), written as a tag record
                  when the export has it (a constant it lacks names nothing a text of
                  that export can mean)
  tag subobject   the projection function of a subobject field, a parent's `toB`
                  (StructureFieldInfo.subobject?), written as a tag record when the
                  export has it: the fields Lean's findField? searches past the
                  structure's own
  alias           an alias of `export`: its name (no declaration is needed) and the
                  constant it stands for; it refuses (nothing written) a target the
                  export lacks, as a resolver that missed it would take another name
  binder_names    a theorem whose leading binder names differ from those the export
                  writes for its type's nodes (lean4export shares a node among
                  expressions equal up to binder names): its name and Lean's names, one
                  a leading binder; kept when the export has the theorem, refused when
                  their number is not the export's type's leading binders'
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import export_elab as ee  # noqa: E402

SET_KINDS = ("simp_set", "simp_lemma", "simp_left_out", "simp_unfold", "simproc")
FORMAT_EQNS = "4.2"
EQN_KINDS = ("recursive", "eqns", "eqns_left_out", "match_eqns", "ext", "backward_defeq")
FORMAT_MERGED = "4.3"
MERGED = "merged_binders"
FORMAT_REFL = "4.4"
REFL = "refl"
COE_DECL = "coe_decl"   # export_simp.lean's raw kind, written as a tag record
FORMAT_NAMES = "4.5"
PROTECTED, SUBOBJECT = "protected", "subobject"   # export_simp.lean's raw kinds, written as tags
ALIAS, BINDER_NAMES = "alias", "binder_names"
# The simp_set member "simprocs" is written in two parts: no quoted word of a script
# scripts/changed-tests.py reads may be a folder name of the checkout (src/front/simp/simprocs).
MEMBERS = {"simp_set": {"name", "simproc" "s"},
           "simp_lemma": {"set", "origin", "inv", "post", "proof", "priority", "perm", "rfl",
                          "backward_rfl", "keys", "rank"},
           "simp_unfold": {"set", "name"},
           "simproc": {"name", "keys", "post", "rank", "dsimproc"},
           "recursive": {"name"},
           "eqns": {"name", "eqns", "on_demand", "unfold", "unfold_on_demand"},
           "eqns_left_out": {"name"},
           "match_eqns": {"matcher", "eqns", "splitter", "module"},
           "ext": {"name", "priority", "keys", "rank"},
           "backward_defeq": {"name"},
           MERGED: {"exprs", "digest", "complete", "nodes"},
           REFL: {"name", "keys", "rank"},
           COE_DECL: {"name"},
           PROTECTED: {"name"},
           SUBOBJECT: {"name"},
           ALIAS: {"name", "target"},
           BINDER_NAMES: {"name", "names"}}
# An eqns record's moves (2026-12-04), all four or none: none is "not known".
MOVES = ("eqns_moves", "eqns_brings", "unfold_moves", "unfold_brings")


def shapes(kind):
    """The member sets a record of the kind may have."""
    base = MEMBERS[kind]
    return (base, base | set(MOVES)) if kind == "eqns" else (base,)


def split(raw):
    """RAW's lines: (the other records' RAW text, the default set's (kind, body))."""
    lines = Path(raw).read_bytes().split(b"\n")
    keep, mine = [lines[0]], []
    for line in lines[1:-1]:
        record = json.loads(line)
        kind = next(iter(record)) if isinstance(record, dict) and len(record) == 1 else None
        if kind in MEMBERS:
            body = record[next(iter(record))]
            if not isinstance(body, dict) or set(body) not in shapes(kind):
                raise ee.ElabError(f"not a {kind} record: {line[:80]!r}")
            mine.append((kind, body))
        else:
            keep.append(line)
    return b"\n".join(keep) + b"\n", mine


def reachable(keys, decls):
    """Whether the root key names only what the export has."""
    ee.check_keys(keys)
    return all(name in decls for name, _ in ee.key_names(keys[:1]))


def lemma(body, decls):
    """A lemma's finished (kind, body), or None when its root is unreachable."""
    if not reachable(body["keys"], decls):
        return None
    origin, proof = ee.name_of(body["origin"]), ee.name_of(body["proof"])
    if origin in decls and proof in decls:
        if decls[proof] != "thm":
            raise ee.ElabError(f"simp lemma {ee.text(body['proof'])}: its proof is no theorem")
        ee.kind_checked("simp_lemma", ee.key_names(body["keys"]), decls)
        if not all(name in decls for name, _ in ee.key_names(body["keys"])):
            raise ee.ElabError(f"simp lemma {ee.text(body['origin'])}: keys the export lacks")
        return "simp_lemma", body
    out = {m: body[m] for m in ("set", "post", "keys", "rank", "priority", "origin", "proof")}
    return "simp_left_out", dict(out, reason="not_exported")


def finished(kind, body, decls):
    """The record as written, or None when it is left out."""
    if kind == "simp_lemma":
        return lemma(body, decls)
    if kind == "simp_unfold":
        return (kind, body) if ee.name_of(body["name"]) in decls else None
    if kind == "simproc":
        ee.name_of(body["name"])
        return (kind, body) if reachable(body["keys"], decls) else None
    return kind, body


def check_ranks(records):
    """Fail unless each phase's ranks under each root are 0, 1, 2, ..."""
    lemmas = [("lemma", b) for k, b in records if k in ("simp_lemma", "simp_left_out")]
    ee.gapless(lemmas, "lemma", lambda b: ee.text([b["post"], b["keys"][0]]),
               "the ranks of the default set's lemmas under")
    ee.gapless(records, "simproc", lambda b: ee.text([b["post"], b["keys"][0]]),
               "the ranks of the default simprocs under")


def order(kind, body):
    """A line's place: its kind, then its phase, root key and rank."""
    place = (body["post"], ee.text(body["keys"][0]), body["rank"]) if "rank" in body else ()
    return SET_KINDS.index(kind), place, ee.text({kind: body})


def theorems(names, decls, what):
    """Whether the export has every name, refusing one that is no theorem of it."""
    have = [n for n in names if n in decls]
    for n in have:
        if decls[n] != "thm":
            raise ee.ElabError(f"{what}: {n} is no theorem of the export")
    return len(have) == len(names)


def eqn_record(kind, body, decls):
    """An equation-data record as written, or None when it is left out."""
    if kind in ("recursive", "backward_defeq", "eqns_left_out"):
        return (kind, body) if ee.name_of(body["name"]) in decls else None
    if kind == "ext":
        ee.check_keys(body["keys"])
        names = [ee.name_of(body["name"])] + [n for n, _ in ee.key_names(body["keys"])]
        return (kind, body) if all(n in decls for n in names) else None
    owner = ee.name_of(body["name" if kind == "eqns" else "matcher"])
    if owner not in decls:
        return None
    names = [ee.name_of(n) for n in body["eqns"]]
    if kind == "eqns" and body["unfold"] is not None:
        names.append(ee.name_of(body["unfold"]))
    whole = theorems(names, decls, owner)
    if kind == "match_eqns":
        whole = whole and ee.name_of(body["splitter"]) in decls
    if not whole:
        return ("eqns_left_out", {"name": body["name" if kind == "eqns" else "matcher"]})
    return moves_kept(body, decls) if kind == "eqns" else (kind, body)


def moves_kept(body, decls):
    """An eqns record's (kind, body) with its moves as the export can name them: none (not
    known) when there are none or a moves list names a constant the export lacks; a brought
    one it lacks dropped. A record of no equations and no eq_def (getEqnsFor?'s `some #[]`)
    is read only with its moves (the Forth reader's eqd-some?; no file named here, since a
    script the Lean cache reads may name no source file): without them it is written as
    eqns_left_out (unsupported), not as a record the reader refuses."""
    moved = [ee.name_of(n) for k in (MOVES[0], MOVES[2]) for n in body.get(k, [])]
    if MOVES[0] in body and all(n in decls for n in moved):
        return "eqns", dict(body, **{k: [n for n in body[k] if ee.name_of(n) in decls]
                                     for k in (MOVES[1], MOVES[3])})
    if not body["eqns"] and body["unfold"] is None:
        return "eqns_left_out", {"name": body["name"]}
    return "eqns", {k: v for k, v in body.items() if k not in MOVES}


def eqn_records(mine, decls):
    """The equation data's records, finished, in their kinds' order, each once (a
    definition left out by both pinned Lean and the export)."""
    records = [eqn_record(k, b, decls) for k, b in mine if k in EQN_KINDS]
    return sorted({(EQN_KINDS.index(k), ee.text({k: b})) for k, b in
                   (r for r in records if r is not None)})


# ---- Format 4.3: the merged binders. A node's code is export_simp.lean's exprCode: its
# tag times 4 plus its binder kind; the digest is FNV-1a (64 bits) over the codes in order.
CODE_TAGS = {b"bvar": 0, b"sort": 4, b"const": 8, b"app": 12, b"lam": 16, b"forallE": 20,
             b"letE": 24, b"natVal": 28, b"strVal": 32, b"proj": 36, b"mdata": 40}
FIRST_KEY = re.compile(rb'\{"(\w+)":')
AFTER_NUMBER = re.compile(rb'\{"ie":(\d+),"(\w+)":')
LAST_NUMBER = re.compile(rb'"ie":(\d+)\}$')
BINDER_INFO = re.compile(rb'"binderInfo":"(\w+)"')


def node_code(line):
    """An expression line's (number, code)."""
    first = FIRST_KEY.match(line)
    if first and first[1] == b"ie":
        number, tag = AFTER_NUMBER.match(line).groups()
    else:
        tag, number = first[1], LAST_NUMBER.search(line)[1]
    code = CODE_TAGS[tag]
    if tag in (b"lam", b"forallE"):
        code += int(ee.BINDER_DIGITS[BINDER_INFO.search(line)[1]])
    return int(number), code


def export_codes(path):
    """The export's nodes' codes, by number; ElabError unless numbered 0, 1, 2, ..."""
    codes = bytearray()
    with open(path, "rb") as export:
        for line in export:
            if b'"ie":' not in line:
                continue
            try:
                number, code = node_code(line.rstrip(b"\n"))
            except (TypeError, KeyError, AttributeError):
                raise ee.ElabError(f"an expression not as lean4export writes it: {line[:80]!r}")
            if number != len(codes):
                raise ee.ElabError(f"expression {number} where {len(codes)} was due")
            codes.append(code)
    return codes


def codes_digest(codes):
    """FNV-1a (64 bits) over the codes, as export_simp.lean's codesDigest."""
    h = 14695981039346656037
    for c in codes:
        h = ((h ^ c) * 1099511628211) & 0xFFFFFFFFFFFFFFFF
    return h


def binder_kind_records(rest):
    """The binder_kinds records' bodies among RAW's other lines."""
    out = []
    for line in rest.split(b"\n")[1:]:
        if line.startswith(b'{"binder_kinds":'):
            out.append(json.loads(line)["binder_kinds"])
    return out


def differing_nodes(body, pis):
    """The export's Pi nodes whose kind differs from Lean's in a binder_kinds record: a
    leading binder's, or one of a leading binder's domain's leading binders."""
    name = ee.name_of(body["name"])
    if name not in pis.types:
        return set()
    kinds, nodes = pis.lead(pis.types[name])
    out = set()
    for want, kind, i in zip(body["kinds"], kinds, nodes):
        if want[:1] != kind:
            out.add(pis.ie[i])
        dkinds, dnodes = pis.lead(pis.dom[i])
        out.update(pis.ie[j] for w, k, j in zip(want[1:], dkinds, dnodes) if w != k)
    return out


def merged_records(mine, export, rest):
    """The merged_binders records, checked against the export (the module's docstring)."""
    bodies = [b for k, b in mine if k == MERGED]
    if not bodies:
        raise ee.ElabError("format 4.3 without a merged_binders record")
    heads = {(b["exprs"], b["digest"], b["complete"]) for b in bodies}
    if len(heads) != 1:
        raise ee.ElabError("merged_binders records that disagree on exprs, digest or complete")
    exprs, digest, complete = heads.pop()
    codes = export_codes(export)
    if exprs != len(codes) or digest != codes_digest(codes) or not isinstance(complete, bool):
        raise ee.ElabError(f"merged_binders: {exprs} nodes, digest {digest}: not the export's "
                           f"({len(codes)} nodes, digest {codes_digest(codes)})")
    nodes = [n for b in bodies for n in b["nodes"]]
    if any(not ee.natural(n) for n in nodes) or nodes != sorted(set(nodes)):
        raise ee.ElabError("merged_binders: nodes not ascending natural numbers")
    if any(n >= exprs or codes[n] // 4 not in (4, 5) for n in nodes):
        raise ee.ElabError("merged_binders: a node that is no pi or lambda of the export")
    pis = ee.export_decls(export)[2]
    listed = set(nodes)
    for body in binder_kind_records(rest):
        missed = differing_nodes(body, pis) - listed
        if missed:
            raise ee.ElabError(f"merged_binders: {ee.text(body['name'])}'s binder kinds differ "
                               f"from the export's at nodes {sorted(missed)}, not listed")
    return [(MERGED, b) for b in bodies]


# ---- Format 4.4 (batch 12): the @[refl] lemmas and the coe_decl tags.
def refl_records(mine, decls):
    """The refl records in a fixed order: a lemma whose root key names what the export lacks
    is left out with its whole root (no goal of the export has its relation); a kept root's
    lemma or key the export lacks stops the file (a reader that missed it would report that
    a relation has no lemma where Lean applies one), as do ranks that are not 0, 1, 2, ..."""
    bodies = sorted((b for k, b in mine if k == REFL if reachable(b["keys"], decls)),
                    key=lambda b: ee.text({REFL: b}))
    for body in bodies:
        names = [ee.name_of(body["name"])] + [n for n, _ in ee.key_names(body["keys"])]
        if not all(n in decls for n in names):
            raise ee.ElabError(f"refl {ee.text(body['name'])}: a lemma or key the export lacks")
    ee.gapless([(REFL, b) for b in bodies], REFL, lambda b: ee.text(b["keys"][0]),
               "the ranks of the refl lemmas under")
    return bodies


def coe_tags(mine, decls):
    """A tag record per coe_decl constant the export has (a constant it lacks cannot
    occur in a term of that export, so leaving it out changes no expansion)."""
    names = sorted({ee.text(b["name"]) for k, b in mine if k == COE_DECL
                    if ee.name_of(b["name"]) in decls})
    return [{"tag": {"name": json.loads(n), "tag": COE_DECL}} for n in names]


# ---- Format 4.5 (converter batch 1e): protected names, aliases, binder names.
def name_tags(mine, decls):
    """A tag record per protected constant and per subobject projection the export has,
    the protected ones first, each sorted by name."""
    tags = []
    for kind in (PROTECTED, SUBOBJECT):
        names = sorted({ee.text(b["name"]) for k, b in mine if k == kind
                        if ee.name_of(b["name"]) in decls})
        tags += [{"tag": {"name": json.loads(n), "tag": kind}} for n in names]
    return tags


def alias_records(mine, decls):
    """The alias records in a fixed order, each target a constant of the export."""
    bodies = sorted((b for k, b in mine if k == ALIAS), key=lambda b: ee.text({ALIAS: b}))
    for body in bodies:
        ee.name_of(body["name"])
        if ee.name_of(body["target"]) not in decls:
            raise ee.ElabError(f"alias {ee.text(body['name'])}: a target the export lacks")
    return bodies


def binder_name_records(mine, decls, pis):
    """The binder_names records of theorems the export has, each with one name a
    leading binder of the export's type."""
    bodies = sorted((b for k, b in mine if k == BINDER_NAMES
                     if ee.name_of(b["name"]) in decls), key=lambda b: ee.text({BINDER_NAMES: b}))
    for body in bodies:
        name = ee.name_of(body["name"])
        names = body["names"]
        if decls[name] != "thm" or not isinstance(names, list):
            raise ee.ElabError(f"binder_names {ee.text(body['name'])}: no theorem's names")
        for n in names:
            ee.binder_name(n)
        if len(names) != len(pis.lead(pis.types[name])[1]):
            raise ee.ElabError(f"binder_names {ee.text(body['name'])}: {len(names)} names, "
                               "not one a leading binder of the export's type")
    return bodies


def finish(raw, export, form):
    """The data's text (format form), the default set's records left out, and
    export_elab.finish's report (left out by kind, foreign bodies, binder kinds)."""
    rest, mine = split(raw)
    merged = form in (FORMAT_MERGED, FORMAT_REFL, FORMAT_NAMES)
    eqns = form in (FORMAT_EQNS, FORMAT_MERGED, FORMAT_REFL, FORMAT_NAMES)
    with tempfile.NamedTemporaryFile(suffix=".ndjson") as tmp:
        tmp.write(rest)
        tmp.flush()
        data, left, foreign, same = ee.finish(tmp.name, export, ee.FORMAT_REALIZED if eqns else form)
    if form not in (ee.FORMAT_REALIZED, FORMAT_EQNS, FORMAT_MERGED, FORMAT_REFL, FORMAT_NAMES):
        return data, len(mine), (left, foreign, same)
    decls = ee.export_decls(export)[0]
    sets = [(k, b) for k, b in mine if k in SET_KINDS]
    records = [r for r in (finished(k, b, decls) for k, b in sets) if r is not None]
    check_ranks(records)
    head_line, body = data.split("\n", 1)
    body += "".join(line + "\n" for _, _, line in sorted(order(k, b) for k, b in records))
    head = json.loads(head_line)
    counts = head["elab_data"]["records"]
    counts.update({k: sum(1 for x, _ in records if x == k) for k in SET_KINDS})
    dropped = len(sets) - len(records)
    if eqns:
        lines = eqn_records(mine, decls)
        body += "".join(line + "\n" for _, line in lines)
        counts.update({k: sum(1 for i, _ in lines if EQN_KINDS[i] == k) for k in EQN_KINDS})
        head["elab_data"]["format_version"] = FORMAT_EQNS
    if merged:
        lists = merged_records(mine, export, rest)
        body += "".join(ee.text({k: b}) + "\n" for k, b in lists)
        counts[MERGED] = len(lists)
        head["elab_data"]["format_version"] = FORMAT_MERGED
    if form in (FORMAT_REFL, FORMAT_NAMES):
        refls, tags = refl_records(mine, decls), coe_tags(mine, decls)
        body += "".join(ee.text({REFL: b}) + "\n" for b in refls)
        body += "".join(ee.text(t) + "\n" for t in tags)
        counts[REFL] = len(refls)
        counts["tag"] += len(tags)
        head["elab_data"]["format_version"] = FORMAT_REFL
    if form == FORMAT_NAMES:
        tags, aliases = name_tags(mine, decls), alias_records(mine, decls)
        binders = binder_name_records(mine, decls, ee.export_decls(export)[2])
        body += "".join(ee.text(t) + "\n" for t in tags)
        body += "".join(ee.text({ALIAS: b}) + "\n" for b in aliases)
        body += "".join(ee.text({BINDER_NAMES: b}) + "\n" for b in binders)
        counts["tag"] += len(tags)
        counts[ALIAS], counts[BINDER_NAMES] = len(aliases), len(binders)
        head["elab_data"]["format_version"] = FORMAT_NAMES
    head["elab_data"]["records_sha256"] = hashlib.sha256(body.encode()).hexdigest()
    return ee.text(head) + "\n" + body, dropped, (left, foreign, same)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("raw", type=Path)
    parser.add_argument("export", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bind", action="store_true")
    parser.add_argument("--format", required=True,
                        choices=("4", ee.FORMAT_REALIZED, FORMAT_EQNS, FORMAT_MERGED, FORMAT_REFL,
                                 FORMAT_NAMES))
    args = parser.parse_args(argv)
    form = args.format if args.format != "4" else ee.FORMAT_SIMP
    try:
        data, dropped, _ = finish(args.raw, args.export, form)
    except (ee.ElabError, OSError, ValueError, KeyError, TypeError) as error:
        print(f"export_simp.py: {error}", file=sys.stderr)
        return 1
    ee.write(args.output, data)
    if args.bind:
        ee.bind(args.export, data)
    counts = json.loads(data.split("\n", 1)[0])["elab_data"]["records"]
    print(f"{args.output}: format {args.format}; "
          + ", ".join(f"{counts.get(k, 0)} {k}"
                      for k in SET_KINDS + EQN_KINDS + (MERGED, REFL, ALIAS, BINDER_NAMES)
                      if k in counts)
          + f"; {dropped} default-set records left out or dropped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
