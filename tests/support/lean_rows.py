"""Runs a Lean file that prints rows and exports, and reads them.

A row is a line `row<TAB>id<TAB>verdict` of pinned Lean's kernel; an export stands between
`ndjson-begin<TAB>id` and `ndjson-end` (tests/cli/shared-depths.lean's kverdict and writeCase).
Used by tests/cli/shared_depths.py and tests/cli/random_terms.py.
"""
import os
import subprocess
import sys
from pathlib import Path


def run(lean, source, extra=None):
    """The rows ({id: verdict}) and exports ({id: text}) that LEAN prints for the file source,
    with the environment's settings extra added."""
    chain = Path(subprocess.run([lean, "--print-prefix"], capture_output=True, text=True,
                                check=True).stdout.strip())
    env = dict(os.environ, LEAN_PATH=str(chain / "lib" / "lean"), **(extra or {}))
    done = subprocess.run([lean, "-DwarningAsError=true", str(source)], env=env,
                          stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600)
    if done.returncode != 0:
        sys.exit(f"Lean failed on {source}:\n{done.stdout[-2000:]}{done.stderr[-2000:]}")
    rows, exports, current, body = {}, {}, None, []
    for line in done.stdout.splitlines(keepends=True):
        if line.startswith("row\t"):
            _, case, verdict = line.rstrip("\n").split("\t", 2)
            rows[case] = verdict
        elif line.startswith("ndjson-begin\t"):
            current, body = line.rstrip("\n").split("\t")[1], []
        elif line.startswith("ndjson-end"):
            exports[current], current = "".join(body), None
        elif current is not None:
            body.append(line)
    return rows, exports
