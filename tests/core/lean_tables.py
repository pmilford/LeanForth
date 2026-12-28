#!/usr/bin/env python3
"""The kernel's tables against pinned Lean's kernel (ADR 0014 Amendment 13): computed
literals with one place each, what whnf_core keeps, one set of tables for type and value.

tests/core/lean-tables/NAME.lean gives right and wrong declarations to pinned Lean's own
kernel, prints each verdict and adds them unchecked, so that the export holds them all. The
committed files are that run: NAME.ndjson, and expected.tsv (file, declaration, verdict).

  lean_tables.py          LeanForth on the committed exports: Lean's verdict for every one (an
                          unsafe definition that Lean accepts is relaxed), and no more steps
                          than STEPS allows. A wrong hit in the literal table shows here as a
                          wrong declaration that passes (faults lit-at-*).
  lean_tables.py --lean   pinned Lean again: the committed files are what it gives now
  lean_tables.py --write  write them

Needs GFORTH; LEAN for the last two, LEANEXPORT in place of the leanexport beside it (the
Makefile sets both to scripts that keep Lean's answers). Test-only."""
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FOLDER = os.path.join(ROOT, "tests/core/lean-tables")
NAMES = sorted(n[:-5] for n in os.listdir(FOLDER) if n.endswith(".lean"))
FUEL = "3000000"
STEPS = {("recursion", "zd6"): 12000, ("recursion", "zd8"): 20000,
         ("recursion", "zi6"): 15000, ("recursion", "zi8"): 25000}
UNSAFE = ("Uwrong", "UwrongR", "Uright")   # collisions.lean's unsafe definitions


def marked(export):
    """The export with the unsafe definitions marked again: leanexport leaves unsafe constants
    out, so collisions.lean exports a safe twin of each."""
    names, out = {}, []
    for line in export.splitlines():
        row = json.loads(line)
        if "str" in row and "in" in row:
            names[row["in"]] = row["str"]["str"]
        if "def" in row and names.get(row["def"]["name"], "").endswith(UNSAFE):
            row["def"].update(safety="unsafe", group="alone")
            row["def"] = dict(sorted(row["def"].items()))
            line = json.dumps(row, separators=(",", ":"))
        out.append(line + "\n")
    return "".join(out)


def run(command, **more):
    got = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                         timeout=600, **more)
    if got.returncode != 0:
        sys.exit("lean_tables: " + command[0] + " failed\n" + got.stdout[-2000:] + got.stderr[-2000:])
    return got.stdout


def lean_files():
    lean = os.path.abspath(os.environ["LEAN"])
    files, rows = {}, []
    tools = os.path.join(run([lean, "--print-prefix"]).strip(), "bin")
    with tempfile.TemporaryDirectory() as folder:
        # leanexport runs the lean it finds in PATH.
        path = dict(os.environ, LEAN_PATH=folder,
                    PATH=tools + ":" + os.environ["PATH"])
        for name in NAMES:
            # Private names hold the file's path below the folder that Lean runs in.
            said = run([lean, "-j2", "-o", f"{folder}/{name}.olean", f"{os.path.basename(FOLDER)}/{name}.lean"],
                       env=path, cwd=os.path.dirname(FOLDER))
            given = [line.split()[1:3] for line in said.splitlines() if line.startswith("M ")]
            rows += [f"{name}\t{one}\t{verdict}\n" for one, verdict in given]
            exporter = os.environ.get("LEANEXPORT") or os.path.join(tools, "leanexport")
            files[name + ".ndjson"] = marked(
                run([exporter, name, "--"] + [one for one, _ in given], env=path))
    files["expected.tsv"] = "".join(rows)
    return files


def expected():
    rows = {}
    with open(os.path.join(FOLDER, "expected.tsv"), encoding="utf-8") as text:
        for line in text:
            name, one, verdict = line.rstrip("\n").split("\t")
            rows.setdefault(name, {})[one] = verdict
    return rows


def differences(name, rows):
    """What LeanForth says of the export's declarations where it should say otherwise."""
    got = subprocess.run([os.path.join(ROOT, "bin/leanforth"), "check", "--no-manifest", "--json",
                          "--fuel", FUEL, os.path.join(FOLDER, name + ".ndjson")],
                         stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=900)
    try:
        said = {row["name"]: row for row in json.loads(got.stdout)["declarations"]}
    except (ValueError, KeyError):
        return [f"{name}: no report, status {got.returncode}: {got.stderr[-500:]}"]
    out = [f"{name}: {one} is {row['verdict']}, a base declaration"
           for one, row in said.items() if one not in rows and row["verdict"] != "accepted"]
    for one, verdict in rows.items():
        want = "relaxed" if verdict == "accepted" and one.endswith(UNSAFE) else verdict
        row = said.get(one, {"verdict": "missing"})
        if row["verdict"] != want:
            out.append(f"{name}: {one} is {row['verdict']}, Lean says {verdict}")
        elif (row.get("fuel") or 0) > STEPS.get((name, one), int(FUEL)):
            out.append(f"{name}: {one} took {row['fuel']} steps, at most {STEPS[name, one]} are right")
    return out


def check():
    rows = expected()
    if sorted(rows) != NAMES:
        sys.exit("lean_tables: expected.tsv and the .lean files name other files")
    wrong = [line for name in NAMES for line in differences(name, rows[name])]
    print("\n".join(wrong[:40]))
    print(f"lean_tables: {sum(map(len, rows.values()))} declarations, {len(wrong)} not as pinned Lean")
    return 1 if wrong else 0


def against_lean(write):
    different = []
    for name, text in lean_files().items():
        path = os.path.join(FOLDER, name)
        if write:
            with open(path, "w", encoding="utf-8") as out:
                out.write(text)
        elif not os.path.exists(path) or open(path, encoding="utf-8").read() != text:
            different.append(name)
    print("lean_tables:", "written" if write else f"differs from pinned Lean: {different}" if different
          else "the committed files are pinned Lean's")
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(check() if len(sys.argv) == 1 else against_lean(sys.argv[1] == "--write"))
