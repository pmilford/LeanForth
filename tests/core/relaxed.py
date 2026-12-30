#!/usr/bin/env python3
"""Lean's relaxed mode for unsafe and partial declarations against pinned Lean (ADR 0023).

tests/core/relaxed/cases.lean gives each case's declarations to pinned Lean's kernel and
writes the case as an export with LeanForth's group marks. The committed files are that run:
relaxed/NAME.ndjson and relaxed/expected.tsv (case, own names, ok, no or unasked, Lean's
message; an unasked case is for tests/core/check-mutual.fs alone).

  relaxed.py           LeanForth on the committed files: every declaration Lean accepts is
                       accepted (safe) or relaxed (unsafe, partial), never the other way
                       round; every one Lean refuses is rejected, by the diagnostic that
                       stands for Lean's message (REASONS)
  relaxed.py --reports the command line on some of them: relaxed is said, counted apart and
                       proves nothing, in the text and the JSON report, the same with 1 and 8
                       workers; no snapshot is written, and --record refuses to read them
  relaxed.py --lean    pinned Lean again: the committed files are what it prints now
  relaxed.py --write   write them

Needs GFORTH (--reports: GFORTH and SCRATCH_DIR), or LEAN for the last two. Test-only."""
import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FOLDER = os.path.join(ROOT, "tests/core/relaxed")
sys.path.insert(0, os.path.join(ROOT, "tests/support"))
from schema_subset import Validator, validate_file  # noqa: E402
# Lean's message, by a part of it, and LeanForth's diagnostic codes for it (core/diagnostics.fs).
REASONS = [("it uses unsafe declaration", {103}),
           ("must not contain partial declaration", {104}),
           ("not tagged as unsafe/partial", {105}),
           ("same safety annotation", {106}),
           ("same universe level parameters", {107}),
           ("duplicate declaration name", {108}),
           ("duplicate universe level parameter", {54}),
           ("unknown constant", {50}),
           ("already been declared", {51}),
           ("incorrect number of universe levels", {52}),
           ("undefined universe level parameter", {53}),
           ("declaration type mismatch", {60}),
           ("application type mismatch", {59}),
           # Lean seeks an inductive Eq; LeanForth's lookup stops before, at the unsafe one (in
           # the wrong mode it would pass that and be refused by its shape, 95).
           ("failed to initialize quot module", {103}),
           ("type expected", {55, 56, 61}),
           ("function expected", {58}),
           ("invalid projection", {91}),
           ("invalid return type", {71}),
           ("is too big for the corresponding inductive datatype", {70}),
           ("must be applied to the parameters", {66}),
           ("duplicate constructor name", {72}),
           ("the kernel refused to evaluate", {92}),
           # Lean meets the unsafe type's own field first, LeanForth the unsafe type.
           ("arg #1 of '_nested.J_1.mk' has a non positive occurrence", {103})]


def lean_run():
    run = subprocess.run([os.environ["LEAN"], os.path.join(FOLDER, "cases.lean")],
                         stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600)
    if run.returncode != 0 or "error" in run.stderr:
        sys.exit("relaxed: Lean failed\n" + run.stdout[-3000:] + run.stderr)
    files, expected, name = {}, [], None
    for line in run.stdout.splitlines():
        if line.startswith("case\t"):
            name = line.split("\t")[1]
            files[name + ".ndjson"] = ""
        elif line.startswith("lean\t"):
            expected.append(name + "\t" + line.split("\t", 1)[1].rstrip("\t"))
        elif line.startswith("{"):
            files[name + ".ndjson"] += line + "\n"
        else:
            sys.exit("relaxed: Lean printed " + line)
    files["expected.tsv"] = "\n".join(expected) + "\n"
    return files


def committed():
    names = [n for n in os.listdir(FOLDER) if n.endswith((".ndjson", ".tsv"))]
    return {n: open(os.path.join(FOLDER, n), encoding="utf-8").read() for n in names}


def expected_rows():
    rows = {}
    for line in committed()["expected.tsv"].splitlines():
        case, own, verdict, message = (line + "\t").split("\t")[:4]
        rows.setdefault(case, []).append((own.split(" "), verdict, message))
    return rows


def forth(cases):
    script = ["include " + os.path.join(ROOT, "tests/core/relaxed.fs")]
    script += [f's" {FOLDER}/{case}.ndjson" table-case' for case in cases]
    run = subprocess.run([os.environ["GFORTH"], "-e", "\n".join(script) + "\nbye"],
                         stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600)
    results, decls, codes = [], [], {}
    for line in run.stdout.splitlines():
        part = line.split("\t")
        if part[0] == "check":
            codes[int(part[1])] = int(part[2])
        elif part[0] == "decl":
            decls.append((int(part[1]), part[2], part[3]))
        elif part[0] == "feed":
            decls.append((-1, "feed", part[1]))
        elif part[0] == "case-end":
            results.append((decls, codes))
            decls, codes = [], {}
    if len(results) != len(cases):
        sys.exit("relaxed: LeanForth stopped\n" + run.stdout[-2000:] + run.stderr[-2000:])
    return results


def is_safe(case, wanted):
    """Per own name, in file order, whether the case's file marks it with a group."""
    marked = []
    for line in open(os.path.join(FOLDER, case + ".ndjson"), encoding="utf-8"):
        if line.startswith(('{"def"', '{"axiom"', '{"opaque"', '{"thm"', '{"quot"')):
            marked.append('"group":' not in line)
        elif line.startswith('{"inductive"'):
            marked += ['"group":' not in line] * (line.count('"type":'))
    return marked[-wanted:]


def differences(case, rows, decls, codes):
    wanted = sum(len(own) for own, _, _ in rows)
    safe, own_decls = is_safe(case, wanted), decls[-wanted:]
    out = [f"{case}: base {n} is {v}" for _, n, v in decls[:-wanted] if v != "ok"]
    k = 0
    for own, verdict, message in rows:
        if verdict == "unasked":
            k += len(own)
            continue
        code = codes.get(own_decls[k][0])
        for name in own:
            _, got_name, got = own_decls[k]
            want = "rejected" if verdict == "no" else "ok" if safe[k] else "relaxed"
            if (got_name, got) != (name, want):
                out.append(f"{case}: {name} is {got_name} {got} ({code}), Lean says {want} {message}")
            k += 1
        reason = [codes_ for part, codes_ in REASONS if part in message]
        if verdict == "no" and (len(reason) != 1 or code not in reason[0]):
            out.append(f"{case}: {own} refused with diagnostic {code}, Lean says {message}")
    return out


def command(case, *options, verb="check"):
    return subprocess.run([os.path.join(ROOT, "bin/leanforth"), verb, "--no-manifest", *options,
                           os.path.join(FOLDER, case + ".ndjson")],
                          stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600)


def schema_errors(name, text, folder):
    path = os.path.join(folder, "report.json")
    with open(path, "w", encoding="utf-8") as out:
        out.write(text)
    with open(os.path.join(ROOT, "schemas", name), encoding="utf-8") as schema:
        return validate_file(Validator(json.load(schema)), path)


def reports():
    """What the command line says of relaxed declarations; the differences found."""
    bad = []

    def must(flag, text):
        if not flag:
            bad.append("reports: " + text)
    relaxed = {"mode-back": (["u", "p", "r", "x"], 0), "partial-two": (["even", "odd", "third"], 1)}
    with tempfile.TemporaryDirectory() as folder:
        for case, (names, code) in relaxed.items():
            text = command(case)
            lines = text.stdout.splitlines()
            said = [line.split(":")[0] for line in lines if line.endswith("; proves nothing")]
            must(said == names, f"{case}: {said} said to prove nothing")
            must(not any(line.startswith(n + ": accepted") for n in names for line in lines),
                 f"{case}: a relaxed one called accepted")
            must(any(f" {len(names)} relaxed" in line for line in lines), f"{case}: the summary")
            must(text.returncode == code, f"{case}: exit {text.returncode}")
            for jobs in ("1", "8"):
                must(command(case, "--jobs", jobs).stdout == text.stdout, f"{case}: {jobs} workers differ")
            report = command(case, "--json").stdout
            must(not schema_errors("check-report-0.4.schema.json", report, folder), f"{case}: report schema")
            verdicts = json.loads(report)
            must([d["name"] for d in verdicts["declarations"] if d["verdict"] == "relaxed"] == names
                 and verdicts["counts"]["relaxed"] == len(names)
                 and verdicts["counts"]["accepted"] + len(names) + code == verdicts["counts"]["declarations"],
                 f"{case}: the JSON counts")
            snapshot = os.path.join(folder, "snapshot")
            saved = command(case, "--save-snapshot", snapshot)
            must("the snapshot was not written: unsupported" in saved.stdout + saved.stderr and saved.returncode != 0
                 and not os.path.exists(snapshot), f"{case}: a snapshot written")
        for case, (names, code) in relaxed.items():
            shown = command(case, verb="print")
            blocks = [b.splitlines() for b in re.split(r"\n(?=(?:Definition|Theorem|Axiom|Opaque|Declaration) )", shown.stdout)]
            said = [b[0].split(" ")[1] for b in blocks if any(re.fullmatch(
                r"  relaxed \((unsafe|partial)\); proves nothing", line) for line in b)]
            must(said == names and shown.returncode == code, f"{case}: print names {said}, exit {shown.returncode}")
            alone = command(case, "--name", names[1], verb="print")
            must(alone.returncode == 0 and "; proves nothing" in alone.stdout and "accepted" not in alone.stdout,
                 f"{case}: print --name {names[1]}")
        record = os.path.join(folder, "record.json")
        run = command("builtin-name", "--record", record)
        must("a declaration of a relaxed group (not supported yet)" in run.stdout + run.stderr
             and run.returncode == 2, "a run record's reader took a relaxed declaration")
    return bad


def main():
    if sys.argv[1:] == ["--reports"]:
        bad = reports()
        if bad:
            sys.exit("\n".join(bad))
        print("relaxed: the reports say relaxed, count it apart, and no snapshot or run record holds it")
        return
    if sys.argv[1:] in (["--write"], ["--lean"]):
        now = lean_run()
        if sys.argv[1] == "--write":
            for name, text in now.items():
                with open(os.path.join(FOLDER, name), "w", encoding="utf-8") as out:
                    out.write(text)
        changed = sorted(n for n in now.keys() | committed().keys() if now.get(n) != committed().get(n))
        if changed:
            sys.exit("relaxed: not what pinned Lean prints: " + ", ".join(changed))
        print(f"relaxed: {len(now) - 1} cases are what pinned Lean prints")
        return
    rows = expected_rows()
    bad = []
    for case, (decls, codes) in zip(rows, forth(list(rows))):
        bad += differences(case, rows[case], decls, codes)
    if bad:
        sys.exit("\n".join(bad))
    count = sum(verdict != "unasked" for r in rows.values() for _, verdict, _ in r)
    print(f"relaxed: {len(rows)} cases, {count} declarations and groups with pinned Lean's verdicts and reasons")


if __name__ == "__main__":
    main()
