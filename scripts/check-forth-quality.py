#!/usr/bin/env python3
"""Enforce the Forth review and quality rules (owner, 2026-11-12). Part of `make test`.

Usage: python3 scripts/check-forth-quality.py [--update-baseline] [--strict | --warn] [--base main]

1. Review coverage. Every commit since START that changes Forth source (src/**/*.fs) must lie in a range
   `BASE..HEAD` listed in docs/development/forth-reviews/LOG.md, i.e. an independent Forth reviewer
   (docs/development/FORTH_REVIEWER.md) has read it and its report is saved beside the log. Strict (a failure) on
   branch main, where merges are tested before a push; a warning on other branches, where agents work before review.
   --strict / --warn override that.
2. Quality ratchet. For every file under src/, the counts below may not grow beyond
   tests/ratchets/forth-quality-baseline.ratchet: words longer than 5 lines, deep stack shuffles (ROT -ROT PICK ROLL 2SWAP 2OVER
   2ROT), return-stack operations, globals, lines over 90 characters, and (owner, 2026-12-31) words of more than 25
   tokens, words with locals, and words with locals without a comment `\\ locals: REASON` (scripts/forth-metrics.py's
   definitions).
   A new file starts from zero long words and long lines, at most 0.15 shuffles and 0.5 return-stack operations per
   word (below the project average of 2026-11-12), no word over 25 tokens, none with locals without a reason, and its
   globals listed in the baseline only by an update.
   --update-baseline rewrites the baseline from the tree; do it only in a commit whose Forth review accepts the
   growth, and say so in the review's log row.
   What is too much is told word by word: those new or changed since the merge base with --base (default BASE, else main).
   The forms of locals that FORTH_STYLE.md, section 4, rules out (a second list in a word, a list inside IF or a loop or
   after >R, locals pushed back in the same order at once, any in src/kernel and src/core) are an error in every word that the
   baseline does not name under "ruled out": the words of 2026-12-31. --update-baseline drops words there and adds none.
3. Library proposals (owner, 2026-11-13, plan 9.4.8f). A LOG.md row dated 2026-11-13 or later whose Findings or
   Open text proposes a new `lib/` file or library word must cite a plan row id (`9.4.8a`, `FE1i-4`, `S2`): a
   library a review proposes is a plan task, never only a note in a report.
"""
import collections
import json
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
metrics = __import__("forth-metrics")

LOG = ROOT / "docs/development/forth-reviews/LOG.md"
BASELINE = ROOT / "tests/ratchets/forth-quality-baseline.ratchet"
START = "3ac0558"     # main when the rule was introduced; earlier commits are the backlog (plan 9.4.5)
RANGE = re.compile(r"`([0-9a-f]{7,40})\.\.([0-9a-f]{7,40})`")


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def reviewed():
    covered = set()
    for base, head in RANGE.findall(LOG.read_text(encoding="utf-8")):
        covered.update(git("rev-list", f"{base}..{head}").split())
    return covered


def unreviewed():
    covered = reviewed()
    commits = git("rev-list", "--no-merges", f"{START}..HEAD").split()
    return [c for c in commits if c not in covered
            and any(p.startswith("src/") and p.endswith(".fs")
                    for p in git("diff-tree", "--no-commit-id", "--name-only", "-r", c).split())]


PROPOSAL = re.compile(r"\b(?:new|propos\w*|extract\w*)\b[^|]{0,60}?(?:\blib/|\blibrar(?:y|ies)\b)", re.I)
PLAN_ID = re.compile(r"\b(?:\d+\.\d+(?:\.\d+)?[a-z]?|FE\d+[a-z]?(?:-\d+)?|S\d+)\b")
LIBRARY_RULE_FROM = "2026-11-13"


def uncited_proposals(text):
    """Rows (dated from LIBRARY_RULE_FROM) that propose a library without citing a plan row id."""
    bad = []
    for row in text.splitlines():
        cells = [c.strip() for c in row.split("|")]
        if len(cells) > 7 and cells[1] >= LIBRARY_RULE_FROM and re.match(r"\d{4}-\d\d-\d\d$", cells[1]):
            findings = cells[6] + " " + cells[7]
            if PROPOSAL.search(findings) and not PLAN_ID.search(findings):
                bad.append(f"{cells[1]} {cells[2]}")
    return bad


LIMIT = f"over {metrics.TOKEN_LIMIT} tokens"
NO_REASON = "locals without a reason"
IN_KERNEL = "locals in src/kernel or src/core"
# The counts whose words are named: which words count, and what is said of each.
NAMED = {
    "long words": (lambda d: d["lines"] > 5, lambda d: f"{d['lines']} lines"),
    LIMIT: (lambda d: d["words"] > metrics.TOKEN_LIMIT, lambda d: f"{d['words']} tokens"),
    "locals": (lambda d: d["locals"], lambda d: f"locals, {d['words']} tokens"),
    NO_REASON: (lambda d: d["locals"] and not d["reason"], lambda d: f"locals, {d['words']} tokens, no `\\ locals: REASON`"),
}
# What the style guide proposes.
SPLIT = ("FORTH_STYLE.md, section 1: split the word where its stack changes meaning, and name the parts; a chain of tests on a "
         "tag is a table of execution tokens; a phrase that stands twice is a word.")
NO_LOCALS = ("FORTH_STYLE.md, section 4: first try without locals: split the word, pass the address of a record, keep a limit or "
             "an execution token on the return stack, use finally, cell-with or an -each word. Where they stay (a call to the "
             "system or C with many arguments, a formula that uses several inputs several times), say why at the word: "
             "\\ locals: REASON.")
ADVICE = {
    "long words": SPLIT, LIMIT: SPLIT, "locals": NO_LOCALS, NO_REASON: NO_LOCALS, IN_KERNEL: NO_LOCALS,
    metrics.SECOND: "One list, at the start of the word: what is found later stays on the stack or goes to a word of its own.",
    metrics.INSIDE: "The list stands before IF, BEGIN and DO; the body of the branch or the loop is a word of its own.",
    metrics.AFTER_R: "The list stands before >R; or the value stays on the stack in place of the return stack.",
    metrics.AT_ONCE: "The values lay where the word needs them: leave the list out, or DUP, 2DUP or 2OVER them.",
}
SHOWN = 12            # words named for one count
DEFINITIONS = {}      # {file: its definitions}, filled by counts()


def ruled_out(name, defs):
    """{form: the words of the file NAME that have it}, each as often as it is defined."""
    found = collections.defaultdict(list)
    for d in defs:
        kernel = d["locals"] and name.startswith(("src/kernel/", "src/core/"))
        for kind in d["ruled out"] + ([IN_KERNEL] if kernel else []):
            found[kind].append(d["name"])
    return {kind: sorted(words) for kind, words in found.items()}


def counts():
    files = sorted((ROOT / "src").rglob("*.fs"))
    defining, naming = metrics.definers(files), metrics.namers(files)
    table = {}
    for path in files:
        name = str(path.relative_to(ROOT))
        defs, stats = metrics.analyse(path, defining, naming)
        DEFINITIONS[name] = defs
        table[name] = {
            "words": len(defs),
            "long words": sum(d["lines"] > 5 for d in defs),
            "shuffles": sum(d["shuffles"] for d in defs),
            "rstack": sum(d["rstack"] for d in defs),
            "globals": stats["globals"],
            "long lines": stats["long lines"],
            **{key: sum(map(NAMED[key][0], defs)) for key in (LIMIT, "locals", NO_REASON)},
        }
        if ruled_out(name, defs):
            table[name]["ruled out"] = ruled_out(name, defs)
    return table


def allowance(name, base, now):
    """The most of each count in NOW: BASE, the file's record, or for a count that no record names what a new file may have."""
    words = now["words"]
    free = {"words": words, "long words": 0, "shuffles": int(0.15 * words),
            "rstack": int(0.5 * words), "globals": 0, "long lines": 0, LIMIT: 0, "locals": words, NO_REASON: 0}
    return {key: (base or {}).get(key, free[key]) for key in now}


def newly_ruled_out(now, base):
    """[(form, word)] of a file's "ruled out" that BASE, its record, does not name (as often)."""
    old = (base or {}).get("ruled out", {})
    return [(kind, word) for kind, words in now.get("ruled out", {}).items()
            for word in (collections.Counter(words) - collections.Counter(old.get(kind, []))).elements()]


def grown():
    """[(file, count or form, word or None, what is said)] of what the baseline does not allow."""
    base = json.loads(BASELINE.read_text()) if BASELINE.exists() else {}
    problems = []
    for name, now in counts().items():
        limit = allowance(name, base.get(name), {k: v for k, v in now.items() if k != "ruled out"})
        problems += [(name, key, None, f"{name}: {key} {now[key]} > {most}") for key, most in limit.items()
                     if key != "words" and now[key] > most]
        problems += [(name, kind, word, f"{name}: {word}: {kind}") for kind, word in newly_ruled_out(now, base.get(name))]
    return problems


def ratchet():
    return [text for _, _, _, text in grown()]


def bodies_at(commit, name):
    """The (word, body) pairs of the file NAME at COMMIT; none when it is not there."""
    shown = subprocess.run(["git", "show", f"{commit}:{name}"], cwd=ROOT, capture_output=True, text=True).stdout
    return {(d["name"], tuple(d["body"])) for d in metrics.analyse_text(shown)[0]}


def explained(problems, base):
    """The lines that say PROBLEMS: for each count its words, new or changed since BASE if any is, the largest first."""
    fork = subprocess.run(["git", "merge-base", base, "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip() or "HEAD"
    lines = []
    for name, key, word, text in problems:
        lines.append("  " + text)
        defs = DEFINITIONS.get(name, [])
        if key in NAMED:
            counted, say = NAMED[key]
            old, words = bodies_at(fork, name), sorted(filter(counted, defs), key=lambda d: -d["words"])
            words = [d for d in words if (d["name"], tuple(d["body"])) not in old] or words
            lines += [f"      {name}:{d['line']} {d['name']}: {say(d)}" for d in words[:SHOWN]]
            lines += [f"      and {len(words) - SHOWN} more"] if len(words) > SHOWN else []
        elif word:
            lines += [f"      {name}:{d['line']} {word}: {d['words']} tokens" for d in defs
                      if d["name"] == word and (key in d["ruled out"] or key == IN_KERNEL)]
    return lines + ["  " + text for text in dict.fromkeys(ADVICE[key] for _, key, _, _ in problems if key in ADVICE)]


def updated(now, base):
    """(NOW as the new baseline, what it does not take: the "ruled out" words that BASE does not name)."""
    left = []
    for name, entry in now.items():
        for kind, word in newly_ruled_out(entry, base.get(name)):
            entry["ruled out"][kind].remove(word)
            left.append(f"{name}: {word}: {kind}")
        kept = {kind: words for kind, words in entry.pop("ruled out", {}).items() if words}
        if kept:
            entry["ruled out"] = kept
    return now, left


def main(argv):
    if "--update-baseline" in argv:
        table, left = updated(counts(), json.loads(BASELINE.read_text()) if BASELINE.exists() else {})
        BASELINE.write_text(json.dumps(table, indent=1, sort_keys=True) + "\n")
        print(f"wrote {BASELINE.relative_to(ROOT)}")
        if left:
            print("not taken, forms of locals that FORTH_STYLE.md, section 4, rules out:\n" + "\n".join("  " + w for w in left))
        return 1 if left else 0
    branch = git("rev-parse", "--abbrev-ref", "HEAD").strip()
    strict = "--strict" in argv or (branch == "main" and "--warn" not in argv)
    failed = False
    missing = unreviewed()
    if missing:
        label = "error" if strict else "warning"
        print(f"forth review {label}: {len(missing)} commit(s) change Forth source without a logged Forth review "
              f"(docs/development/forth-reviews/LOG.md):")
        for c in missing:
            print("  " + git("log", "-1", "--format=%h %s", c).strip())
        failed = strict
    proposals = uncited_proposals(LOG.read_text(encoding="utf-8"))
    if proposals:
        print("forth review log: rows propose a library without a plan row id (AGENTS.md, Reuse first):")
        print("\n".join("  " + r for r in proposals))
        failed = True
    problems = grown()
    if problems:
        print("forth quality ratchet: counts grew beyond tests/ratchets/forth-quality-baseline.ratchet "
              "(refactor, or update the baseline in a reviewed commit):")
        base = argv[argv.index("--base") + 1] if "--base" in argv else os.environ.get("BASE") or "main"
        print("\n".join(explained(problems, base)))
        failed = True
    if not failed:
        print(f"forth quality: ratchet holds; review log covers Forth changes since {START}"
              + ("" if not missing else " except the warned commits"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
