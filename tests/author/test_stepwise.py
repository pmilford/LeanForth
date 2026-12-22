#!/usr/bin/env python3
"""LeanForth texts checked one declaration at a time by the kernel's session, as checked whole.

Usage (from the repository root): GFORTH=... python3 tests/author/test_stepwise.py [NAME.lf ...]

For every fixture of tests/author and tests/author/wrong that runs, tests/author/stepwise.fs
writes the records the check command gives the kernel; this script splits them into steps
(split) and stepwise.fs checks them one by one in a session, then the text whole: each
declaration must end with the same outcome and the same fuel. A fixture whose text stops with
an error has no declaration to check; those must be the ones named in STOPS. Finite evidence
about these files; it never accepts a theorem.
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile

from check_author import HERE, library_of

PARTS = ("type", "value", "body", "fn", "arg", "struct", "rhs")   # keys whose value is an "ie"
DECLARATIONS = ("thm", "def", "axiom")
LIMIT = 300
# Texts with an error of their own, and one with import stubs (error 48), which check refuses.
STOPS = ["10a-missing-app", "10b-typo", "10c-universe", "10d-case", "13-structure-ctor",
         "17-long-line"]


def parts(record):
    """The expression numbers a record's object names."""
    return [value for key, value in record.items() if key in PARTS]


def renumbered(record, number):
    return {key: number[value] if key in PARTS else value for key, value in record.items()}


def split(lines):
    """The steps of an export's lines: for each declaration the metadata, every name and level
    and the expressions it reaches, numbered again from 0, then its own record."""
    head, expressions, declarations = [], {}, []
    for line in lines:
        record = json.loads(line)
        kind = next(iter(record))
        if "ie" in record:
            expressions[record["ie"]] = record
        elif kind in DECLARATIONS:
            declarations.append((kind, record[kind]))
        else:
            head.append(line)
    for kind, declaration in declarations:
        reached, todo = set(), parts(declaration)
        while todo:
            node = todo.pop()
            if node not in reached:
                reached.add(node)
                shape = next(value for key, value in expressions[node].items() if key != "ie")
                todo += parts(shape) if isinstance(shape, dict) else []
        number = {node: k for k, node in enumerate(sorted(reached))}
        step = list(head)
        for node in sorted(reached):
            record = {key: number[node] if key == "ie" else
                      renumbered(value, number) if isinstance(value, dict) else value
                      for key, value in expressions[node].items()}
            step.append(json.dumps(record, ensure_ascii=False, separators=(",", ":")))
        step.append(json.dumps({kind: renumbered(declaration, number)}, ensure_ascii=False,
                               separators=(",", ":")))
        yield step


def stepwise(path, *arguments):
    command = [os.environ.get("GFORTH", "gforth"), "tests/author/stepwise.fs", str(path)]
    command += [library_of(path) or "-", *arguments]
    return subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                          timeout=LIMIT)


def judged(path, work):
    """(declarations, differing) of one text; None when the text itself stops."""
    run = stepwise(path, "records")
    if run.returncode:
        assert "stopped: " in run.stdout and "the text" in run.stdout, run.stdout + run.stderr
        return None
    steps = list(split(line for line in run.stdout.splitlines() if line.startswith("{")))
    file = pathlib.Path(work) / "steps"
    file.write_text("".join("\n".join(step) + "\n\n" for step in steps), encoding="utf-8")
    run = stepwise(path, str(file))
    verdicts = [line for line in run.stdout.splitlines() if line.endswith((" same", " DIFFERENT"))]
    assert len(verdicts) == len(steps) > 0, run.stdout + run.stderr
    differing = [line for line in verdicts if line.endswith("DIFFERENT")]
    assert run.returncode == (1 if differing else 0), run.stdout + run.stderr
    return verdicts, differing


def main():
    given = [HERE / name for name in sys.argv[1:]]
    stopped, count, failed, outcomes = [], 0, 0, {}
    with tempfile.TemporaryDirectory() as work:
        for path in given or sorted(HERE.glob("*.lf")) + sorted(HERE.glob("wrong/*.lf")):
            result = judged(path, work)
            if result is None:
                stopped.append(path.stem)
                continue
            count += len(result[0])
            failed += len(result[1])
            for line in result[0]:
                outcomes[line.split()[0]] = outcomes.get(line.split()[0], 0) + 1
            for line in result[1]:
                print(f"{path.name}: {line}")
    print(f"stepwise: {count} declarations, {failed} different; {outcomes}; "
          f"texts that stop: {' '.join(stopped)}")
    if not given and stopped != STOPS:
        print(f"the texts that stop should be {' '.join(STOPS)}")
        failed += 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
