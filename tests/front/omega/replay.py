#!/usr/bin/env python3
"""The omega helper replay (batch O1): every helper theorem Lean's omega wrote in Init, replayed
by pinned Lean (replay.lean) and by LeanForth (replay.fs, by-omega's core) on the same input,
the helper's binders, and the two results compared node for node.

    python3 tests/front/omega/replay.py EXPORT DATA WORK

EXPORT is Init's export and DATA its elaboration data, machine-local (on the development
machine .claude/work/simp-e/init-eqns.ndjson and init-eqns.elab.ndjson); without them a run
says SKIPPED, NOT RUN and exits 0, and a recorded run (REQUIRE_INIT_SNAPSHOT=1) fails. WORK
keeps both sides' output (lean.txt, names.txt, forth.txt). Both replays see only the binders
the helper kept (the hypotheses omega read and did not use are gone), so Lean's own replay
gives the stored helper for about half; LeanForth is judged against Lean's replay, which saw
the same input. Each helper is
K: LeanForth's helper type and value equal Lean's replay's: both the stored helper (K1), or
   the same digests (K2; replay.lean's header: a 64-bit hash of the terms' graph);
U: LeanForth stops (not supported yet), with the word that refused;
L: Lean's own replay fails (a helper omega wrote under options, after bv_omega's simp ...);
M: no declaration of that name in the export;
D: anything else, which fails the run (a term other than Lean's is a bug).
A sample (both sides): OMEGA_REPLAY_EVERY=k every k-th helper from the first, then
OMEGA_REPLAY_LIMIT=n the first n of those; OMEGA_REPLAY_JOBS=j splits LeanForth's run over j
processes (each loads the export, about 100 s). The report ends with the slowest helpers.
"""
import collections
import os
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN_TEXT = ROOT / "tests/front/omega/replay.lean"
FORTH = ROOT / "tests/front/omega/replay.fs"
LINE = re.compile(r"^(\S+) (same|stop|digest|missing)(?: (.*))?$")
OMEGA_WORD = re.compile(r"(?:om|pb|fm|mp|lc|rk|ck|fbc|clo|cast|fin|an|sp|rj|fact|not|split|try)-")
FRAME = re.compile(r"\.fs:\d+:\d+:\s+\d+ \$[0-9a-f]+ (\S+)")
PLUMBING = {"si-save", "perform", "execute", "catch", "throw", "lf-must", "lf-meta-at", "lf-unported",
            "lf-reject", "lf-must-at"}
CODES = {"-4201": "invalid", "-4202": "out of fuel", "-4203": "unknown", "-4204": "rejected",
         "-4205": "unsupported", "-4206": "full"}


def tool(name, default):
    return os.environ.get(name) or default


def parse(text):
    """name -> (kind, rest): same, stop (its code and backtrace), digest (type and value, lower
    case), missing. A stop's backtrace runs over the lines after it, up to </bt>."""
    out, last = {}, None
    for line in text.splitlines():
        match = LINE.match(line)
        if match:
            last = match.group(1)
            out[last] = (match.group(2), (match.group(3) or "").strip().lower())
        elif last and out[last][0] == "stop" and "</bt>" not in out[last][1]:
            out[last] = ("stop", out[last][1] + " " + line.strip().lower())
    return out


def reason(detail):
    """A stop's outcome, the innermost word of the backtrace that is not plumbing (a catch, a
    must) and the innermost omega word, when it is another."""
    code = detail.split(" ", 1)[0]
    words = [w for w in FRAME.findall(detail) if w not in PLUMBING]
    omega = [w for w in words if OMEGA_WORD.match(w)]
    text = CODES.get(code, code) + (f" at {words[0]}" if words else "")
    return text + (f" in {omega[0]}" if omega and omega[0] != words[0] else "")


def judge(lean, forth):
    if forth[0] == "missing":   # the export has no declaration of that name
        return "M"
    if lean[0] == "stop":   # Lean's own replay fails on the helper's binders
        return "L"
    if forth[0] == "stop":
        return "U"
    if forth == lean:   # both the stored helper (K1), or both the same digests (K2)
        return "K1" if forth[0] == "same" else "K2"
    return "D"


def run_forth(export, data, work, names, jobs):
    """LeanForth's replay of names, round robin over jobs processes: their output and failures."""
    procs = []
    for k in range(max(1, min(jobs, len(names)))):
        part = work / f"names-{k}.txt"
        part.write_text("".join(n + "\n" for n in names[k::max(1, jobs)]), encoding="utf-8")
        command = f's" {export}" s" {data}" s" {part}" omega-replay bye'
        sink = open(work / f"forth-{k}.txt", "w", encoding="utf-8")
        procs.append((subprocess.Popen([tool("GFORTH", "gforth"), str(FORTH), "-e", command],
                                       cwd=ROOT, stdout=sink, stderr=subprocess.STDOUT), sink, k))
    text, failed = "", []
    for proc, sink, k in procs:
        try:
            code = proc.wait(timeout=36000)
        except subprocess.TimeoutExpired:
            proc.kill()
            code = "timeout"
        sink.close()
        text += (work / f"forth-{k}.txt").read_text(encoding="utf-8", errors="replace")
        if code != 0:
            failed.append(f"forth-{k}.txt: exit {code}")
    (work / "forth.txt").write_text(text, encoding="utf-8")
    return text, failed


TIME = re.compile(r"^(\S+) ms (\d+) (\d+)$", re.M)


def main(argv):
    if len(argv) != 4:
        print(__doc__)
        return 2
    export, data, work = (pathlib.Path(arg) for arg in argv[1:])
    if not export.exists() or not data.exists():
        if os.environ.get("REQUIRE_INIT_SNAPSHOT") == "1":
            print(f"omega replay: {export} or {data} missing")
            return 1
        print("omega replay: SKIPPED, NOT RUN (no Init export or elaboration data)")
        return 0
    work.mkdir(parents=True, exist_ok=True)
    lean = subprocess.run([tool("LEAN", "lean"), str(LEAN_TEXT)], cwd=ROOT, capture_output=True,
                          text=True, timeout=3600)
    (work / "lean.txt").write_text(lean.stdout + lean.stderr, encoding="utf-8")
    if lean.returncode != 0:
        print(f"omega replay: pinned Lean exit {lean.returncode}; see {work / 'lean.txt'}")
        return 1
    want = parse(lean.stdout)
    names = list(want)   # Lean's replay printed the sample
    (work / "names.txt").write_text("".join(n + "\n" for n in names), encoding="utf-8")
    out, failed = run_forth(export, data, work, names,
                            int(os.environ.get("OMEGA_REPLAY_JOBS") or 1))
    got = parse(out)
    counts, reasons, differ = collections.Counter(), collections.Counter(), []
    lean_same = sum(want[name][0] == "same" for name in names)
    for name in names:
        verdict = judge(want[name], got.get(name, ("missing", "")))
        if got.get(name) is None:
            verdict = "D"
        counts[verdict] += 1
        if verdict == "U":
            reasons[reason(got[name][1])] += 1
        if verdict == "D":
            differ.append(name)
    print(f"omega replay: {len(names)} helpers: K {counts['K1'] + counts['K2']} (K1 {counts['K1']} "
          f"the stored helper, K2 {counts['K2']} Lean's replay's other term), U {counts['U']}, "
          f"D {counts['D']}, L {counts['L']} (Lean's own replay stops), M {counts['M']} (not in "
          f"the export); Lean's replay gives the stored helper for {lean_same}")
    (work / "verdicts.txt").write_text(
        "".join(f"{judge(want[n], got.get(n, ('missing', '')))} {n}\n" for n in names),
        encoding="utf-8")
    for word, n in reasons.most_common(12):
        print(f"  U {n:5}  {word}")
    for name in differ[:20]:
        print(f"  D {name} (Lean {want[name][0]}, LeanForth {got.get(name, ('none',))[0]})")
    times = sorted(((int(t), int(c), n) for n, c, t in TIME.findall(out)), reverse=True)
    if times:
        print(f"  LeanForth: {sum(t for t, _, _ in times) / 1000:.0f} s over {len(times)} helpers "
              f"(the export's loading not counted); slowest, ms in all and to the closure:")
    for total, close, name in times[:5]:
        print(f"    {total:7} {close:7}  {name}")
    if failed:
        print(f"omega replay: gforth {', '.join(failed)} in {work}")
        return 1
    return 1 if differ else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
