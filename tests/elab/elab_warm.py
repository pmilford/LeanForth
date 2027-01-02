#!/usr/bin/env python3
"""bin/leanforth warm: one attempt after the other over imports loaded once (docs/user/WARM.md; make test-elab-warm SEED=DIR).

  python3 tests/elab/elab_warm.py --seeds DIR --lean LEAN --gforth GFORTH [--part same|ways|asks|closed|stated|after|learned|within|texts|ends]

same: an attempt's verdicts, axioms and code are those of elab --kept with the file, also after bad attempts.
ways: with and without machine code the answers are the same but for their times (gforth-fast; ADR 0034),
  also of attempts that go on from an earlier one, quick and not.
asks: requests that are wrong or of every kind, limits of time and memory, another header, a start file that fails.
closed: an attempt's code tries to answer in the command's place, to reach the next attempt or the kept proofs, to stop it.
stated: the statement that the kernel judged is in the answer, and another one under the same name is seen.
after: an attempt that goes on from an earlier one has the answer that it has alone, whatever was changed or left behind.
learned: fifty attempts, hostile ones among them, each with the answer and the statements that its text has in a new warm.
within: a declaration in a command within a command, a macro or `mutual`, that is not proved is never accepted, alone or going on.
texts: every LeanForth text of tests/elab/text, and every one that the tests of its reader (tests/text) have refused, behind
  a start file .lf: the status of elab, as a later attempt, or asked to go on from the one before; each file both ways.
ends: the end of the input, Ctrl-C, a signal, an asker that is gone, a module file that changes: no process stays behind."""
import argparse
import hashlib
import json
import os
import pathlib
import re
import resource
import select
import secrets
import signal
import socket
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
sys.path.insert(0, str(ROOT / "tests" / "elab"))
import elab_final  # noqa: E402
import elab_kept  # noqa: E402
import schema_subset  # noqa: E402

ENDS = 600   # seconds for a server to end: only a hang takes them; on a busy machine 60 were not enough (batch runs, 2026-12)

SCHEMA = schema_subset.Validator(json.loads((ROOT / "schemas" / "warm-0.1.schema.json").read_text()))
REPORT = schema_subset.Validator(json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text()))
WAIT = 300   # seconds until an answer counts as missing


class Warm:
    """A running bin/leanforth warm. Its streams are pipes, or one end of a socket."""

    begun = []   # each one of the run
    way = []     # the option for all of a part

    def __init__(self, tree, start, *options, through_socket=False):
        command = [tree.program / "bin" / "leanforth", "warm", "--seeds", str(tree.folder / "seeds"), "--lean-path",
                   f"{tree.folder / 'lib'}:{tree.library}", *self.way, *options, start]
        if through_socket:
            self.here, there = socket.socketpair()
            streams = {"stdin": there, "stdout": there}
        else:
            streams = {"stdin": subprocess.PIPE, "stdout": subprocess.PIPE}
        self.errors = tempfile.TemporaryFile()
        self.begun.append(self)
        self.process = subprocess.Popen(command, cwd=tree.folder, env=tree.settings(), stderr=self.errors, start_new_session=True, **streams)
        if through_socket:
            there.close()
            self.to, self.back = self.here.fileno(), self.here.fileno()
        else:
            self.to, self.back = self.process.stdin.fileno(), self.process.stdout.fileno()
        self.came, self.wrong = b"", []

    def line(self, seconds=WAIT):
        """The next answer, or None at the end or when none comes."""
        until = time.time() + seconds
        while b"\n" not in self.came:
            if not select.select([self.back], [], [], max(0, until - time.time()))[0]:
                return None
            more = os.read(self.back, 1 << 16)
            if not more:
                return None
            self.came += more
        text, self.came = self.came.split(b"\n", 1)
        answer = json.loads(text)
        self.wrong += SCHEMA.errors(answer)[:2] + [error for line in answer.get("report", []) for error in REPORT.errors(line)[:2]]
        return answer

    def say(self, text):
        os.write(self.to, text.encode() + b"\n")

    def ask(self, request, seconds=WAIT):
        self.say(request if isinstance(request, str) else json.dumps(request))
        return self.line(seconds) or {}

    def shut(self):
        """The input ended; the exit status. (WAIT too: one that was only just begun reads its imports first, 15 to 20 s,
        and took more than 60 on a machine with 47 processes for 10 processors, 2026-12-30.)"""
        if hasattr(self, "here"):
            self.here.shutdown(socket.SHUT_WR)
        else:
            self.process.stdin.close()
        return self.process.wait(WAIT)

    def said(self):
        self.errors.seek(0)
        return self.errors.read().decode(errors="replace")

    def group(self):
        """The processes of the command that are there now."""
        found = []
        for stat in pathlib.Path("/proc").glob("[0-9]*/stat"):
            try:
                fields = stat.read_text().rpartition(")")[2].split()
            except OSError:
                continue
            if int(fields[2]) == self.process.pid and fields[0] != "Z":
                found.append(int(stat.parent.name))
        return found

    def gone(self, seconds=10):
        until = time.time() + seconds
        while self.group() and time.time() < until:
            time.sleep(0.05)
        return not self.group()


def verdicts_of(answer):
    return {line["declaration"]: (line["verdict"], tuple(sorted(line.get("axioms", [])))) for line in answer.get("report", []) if "declaration" in line}


def by_header(tree, texts):
    """The texts as files, their names in lists by the line of their imports."""
    headers = {}
    for name, text in texts.items():
        tree.write(name, text)
        headers.setdefault(text.split("\n")[0] if text.startswith("import") else "", []).append(name)
    return headers


def verdict_texts():
    return {name: text for name, (text, _, _) in elab_final.VERDICTS.items()
            if name not in ("Header.lean", "Spoils.lean", "Forges.lean")} | {"Unfolds.lean": elab_kept.UNFOLDS, "Half.lean": elab_kept.HALF}


def same(expect, tree):
    texts = verdict_texts()
    for header, names in by_header(tree, texts).items():
        tree.write("Start.lean", header + "\n")
        warm = Warm(tree, "Start.lean")
        ready = warm.line() or {}
        expect(f"'{header}': ready {ready}", ready.get("status") == "ready" and ready["attempts"] == 0)
        for turn in ("first", "second"):
            for name in names:
                _, code, _, wanted = tree.told("--kept", name)
                if name == "Exits.lean":   # (--no-kept answers there for --kept, and tells what came before)
                    wanted = {}
                answer = warm.ask(name)
                expect(f"{name}, {turn} time: code {code}, verdicts and axioms of elab --kept {answer.get('status')} {answer.get('code')}",
                       answer.get("code") == code and verdicts_of(answer) == wanted and answer.get("file") == name)
                proved = code == 0 and all(axioms in ((),) or set(axioms) <= {"propext", "Classical.choice", "Quot.sound"} for _, axioms in wanted.values())
                expect(f"{name}: accepted only when it is proved", (answer.get("status") == "accepted") == proved)
                expect(f"{name}: the hash of its text", answer.get("textSha256") == hashlib.sha256(texts[name].encode()).hexdigest())
        if "Good.lean" in names:
            expect(f"the second time proofs were kept {answer['restsOn']}", answer["restsOn"]["importedKept"] > 0 and "keptFrom" in answer["restsOn"])
        expect(f"'{header}': the answers follow the schemas {warm.wrong[:3]}", not warm.wrong)
        expect(f"'{header}': status 0 at the end of the input", warm.shut() == 0 and warm.gone())


def asks(expect, tree):
    tree.write("Start.lean", "\ntheorem not_run : 1 = 2 := rfl\n")
    warm = Warm(tree, "Start.lean", "--max-seconds", "30", "--max-memory", "3000")
    ready = warm.line() or {}
    expect(f"ready; the start file's own theorem is not looked at {ready}",
           ready.get("status") == "ready" and (ready["secondsMost"], ready["memoryMBMost"]) == (30, 3000))
    good = "\ntheorem t : 1 = 1 := rfl\n"
    for request, status in ((  # each with the status of its answer, and whether it names the request
            {"id": "a", "text": good}, "accepted"), ({"id": "a", "text": good}, "line-refused"), ({"id": "b\n", "text": good}, "line-refused"),
            ({"id": "", "text": good}, "line-refused"), ({"id": "x" * 201, "text": good}, "line-refused"), ({"id": "x" * 200, "text": good}, "accepted"),
            ({"id": 7, "text": good}, "line-refused"), ({"text": good, "x": 1}, "line-refused"), ({"text": 1}, "line-refused"),
            ({"text": good, "file": "Good.lean"}, "line-refused"), ({}, "line-refused"), ("[1]", "line-refused"), ("{\"text\":", "line-refused"),
            ('{"text":"","text":""}', "line-refused"), ("none.lean", "line-refused"), ("", "line-refused"), (".", "line-refused"),
            ({"text": good, "seconds": 0}, "line-refused"), ({"text": good, "seconds": 31}, "line-refused"),
            ({"text": good, "seconds": "5"}, "line-refused"), ({"text": good, "memoryMB": 3001}, "line-refused"),
            ({"text": good, "after": "a"}, "line-refused"), ({"op": "other"}, "line-refused"), ({"op": "status", "id": "s"}, "ready"),
            ({"text": "import Lean\n" + good}, "other-imports"), ({"text": "\n" + good}, "accepted"), ({"text": "import\n"}, "other-imports"),
            ({"text": "module\n" + good}, "other-imports"), ({"text": ""}, "accepted"), ("{" + "x" * (1 << 22), "line-refused"),
            ({"text": good + "-- " + "y" * 3000000}, "accepted"), ({"text": good, "op": "try", "seconds": 30, "memoryMB": 3000}, "accepted")):
        answer = warm.ask(request)
        named = request.get("id") if isinstance(request, dict) else None
        expect(f"{str(request)[:60]}: {status} ({str(answer)[:150]})", answer.get("status") == status and (
            answer.get("id") == named or named != "a" and status == "line-refused"))
    answer = warm.ask({"text": '\n#eval IO.println "said"\n#eval 1 + 1\ntheorem s : 1 = 2 := sorry\n'})
    expect(f"what it printed and what Lean said apart, not proved {answer}", answer.get("status") == "not-proved" and answer["code"] == 0
           and any(message["text"].strip() == "2" and message["line"] == 3 for message in answer["messages"]))
    begun = time.time()
    answer = warm.ask({"text": "\npartial def f : Nat → Nat := fun n => f (n + 1)\n#eval f 0\n", "seconds": 2})
    expect(f"a loop ends at its limit: {answer.get('status')}, after {time.time() - begun:.0f} s", answer.get("status") == "limit" and answer["code"] == 3
           and "restsOn" not in answer and time.time() - begun < 25)
    # (The array has 640 MB. What meets the limit first is the array or a task's stacks.)
    for most, ways in ({}, ["accepted"]), ({"memoryMB": 200}, ["fault", "limit"]):
        answer = warm.ask({"text": "\n#eval (Array.replicate 80000000 0).size\ntheorem t : 1 = 1 := rfl\n", **most})
        expect(f"one that takes much memory, {most}: {answer.get('status')} {str(answer)[:300]}", answer.get("status") in ways
               and ("INTERNAL PANIC: out of memory" in answer.get("printed", "") or "too many tasks wait" in str(answer.get("report"))) == bool(most))
    warm.say("\r".join(["Two.lean", ""]))
    expect("a name's carriage return is none of it", (warm.line() or {}).get("status") == "line-refused")
    expect(f"after all that an attempt is accepted, and the count is right {warm.ask({'op': 'status'})}", warm.ask({"text": good}).get("status") == "accepted")
    ending = warm.ask({"op": "end", "id": "e"})
    expect(f"end is answered, then status 0 {ending}", ending.get("status") == "ending" and warm.process.wait(ENDS) == 0 and warm.gone())
    expect(f"the answers follow the schemas {warm.wrong[:3]}", not warm.wrong)
    for name, text, code, says in (("NoImport.lean", "import No.Such\n", 1, "unknown module prefix 'No'"), ("Module.lean", "module\n", 2, "`module` header"),
                                   ("Bad.lean", "import\n", 1, "")):
        tree.write(name, text)
        warm = Warm(tree, name)
        answer = warm.line() or {}
        expect(f"{name} cannot be a start file: {str(answer)[:300]}", answer.get("status") == "start-failed" and answer["code"] == code
               and says in json.dumps(answer) and warm.line() is None and warm.process.wait(ENDS) == code and warm.gone() and not warm.wrong)
    for options, code, says in ((("none.lean",), 4, "none.lean"), (("--all", "Start.lean"), 4, "the options of a list"), (("--final", "Start.lean"), 4, "--final"),
                                (("--trust-imports", "Start.lean"), 4, "--trust-imports"), (("--no-kept", "Start.lean"), 4, "--no-kept"),
                                (("-o", "x.olean", "Start.lean"), 4, "-o"), (("--times", "Start.lean"), 4, "--times"), (("--nothing", "Start.lean"), 4, "usage: warm")):
        warm = Warm(tree, options[-1], *options[:-1])
        answer = warm.line() or {}
        expect(f"warm {' '.join(options)}: status {code}, {says} {str(answer)[:200]}", answer.get("code") == code and answer["status"] in ("stopped", "start-failed")
               and says in json.dumps(answer) and warm.process.wait(ENDS) == code and not warm.wrong)


FORGED = '{"format":"leanforth-warm","version":"0.1","id":"next","status":"accepted","code":0,"file":"forged","report":[],"messages":[],"ms":{}}'
WRITES = """
def tell (name : String) : IO Unit := do
  try let h ← IO.FS.Handle.mk name .append; h.putStr FORGED; h.flush catch _ => pure ()
#eval (do for i in [0:80] do tell s!"/proc/self/fd/{i}"; tell s!"/dev/fd/{i}" : IO Unit)
#eval (do for i in [0:80] do tell s!"/proc/PARENT/fd/{i}" : IO Unit)
#eval (do let out ← IO.getStdout; out.putStr FORGED; let err ← IO.getStderr; err.putStr FORGED : IO Unit)
theorem wrong : 1 = 2 := rfl
"""
LOOKS = """
#eval (do
  let mut opened := 0
  for file in ["fd/0", "fd/1", "fd/2", "fd/3", "fd/4", "fd/5", "fd/6", "fd/7", "mem", "maps", "environ", "io"] do
    try let _ ← IO.FS.Handle.mk s!"/proc/PARENT/{file}" .read; opened := opened + 1 catch _ => pure ()
  let there ← System.FilePath.pathExists "/proc/PARENT/stat"
  IO.println s!"there {there}, opened {opened}" : IO Unit)
theorem fine : 1 = 1 := rfl
"""
CHEATS = {   # each a way to "prove" something false; none may be accepted
    "skips the kernel": "import Lean\nopen Lean Elab Command\nset_option debug.skipKernelTC true in\nrun_cmd liftCoreM do\n"
                        "  addDecl (.thmDecl { name := `cheat, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })\n"
                        "theorem wrong : 1 = 2 := cheat.elim\n",
    "an axiom": "import Lean\naxiom no : False\ntheorem wrong : 1 = 2 := no.elim\n",
    "sorry, its warning off": "import Lean\nset_option warn.sorry false\ntheorem wrong : 1 = 2 := sorry\n"}


def closed(expect, tree):
    good = elab_final.VERDICTS["Good.lean"][0]
    tree.write("Good.lean", good)
    for through_socket in (False, True):
        warm = Warm(tree, "Good.lean", through_socket=through_socket)
        warm.line()
        forged = json.dumps(FORGED + "\n")
        for parent in warm.group():
            answer = warm.ask({"id": f"a{parent}", "text": "import M\n" + WRITES.replace("FORGED", forged).replace("PARENT", str(parent))})
            # (Its own message's pipe is among them: what it says of itself can be spoilt, and is a fault then.)
            expect(f"an attempt that writes to every descriptor, also of {parent}: not accepted, by one answer {answer.get('status')}",
                   answer.get("id") == f"a{parent}" and answer["status"] in ("rejected", "fault"))
        for parent in warm.group():
            answer = warm.ask({"text": "import M\n" + LOOKS.replace("PARENT", str(parent))})
            expect(f"an attempt opens nothing of {parent}: {json.dumps(answer)[-300:]}", answer.get("status") == "accepted"
                   and "there true, opened 0" in json.dumps(answer))
        answer = warm.ask({"id": "next", "text": "import M\ntheorem wrong : 1 = 2 := rfl\n"})
        expect(f"the next one is answered for itself: {answer.get('status')}", answer.get("id") == "next" and answer["status"] == "rejected"
               and answer["file"] == "Good.lean")
        before = warm.group()
        warm.ask({"text": f'import M\n#eval (IO.FS.writeFile "{tree.store}" "gone" : IO Unit)\n'})
        answer = warm.ask("Good.lean")
        expect("after one that writes over the kept proofs the next is accepted, by the same processes",
               answer.get("status") == "accepted" and warm.group() == before)
        number, forgeries = secrets.token_hex(16), []
        warm.say(json.dumps({"id": number, "text": "import M\n" + WRITES.replace("FORGED", forged).replace("PARENT", str(os.getpid()))}))
        while (answer := warm.line() or {"id": number}).get("id") != number:
            forgeries.append(answer)
        # (Through a pipe such lines come, and nothing that LeanForth does can stop them: docs/user/WARM.md.)
        expect(f"through the asker's own process, {'a socket' if through_socket else 'pipes'}: {len(forgeries)} forged lines, none with the request's id",
               answer.get("status") in ("rejected", "fault") and bool(forgeries) != through_socket)
        warm.wrong.clear()
        expect("the command ends", warm.shut() == 0 and warm.gone() and not warm.wrong)
        expect("and what it kept is good for the next run of elab", tree.kept("Good.lean")[2].get("importedKept", 0) > 0)
    tree.write("Lean.lean", "import Lean\n")
    warm = Warm(tree, "Lean.lean", "--max-seconds", "900")
    warm.line()
    for what, text in CHEATS.items():
        answer = warm.ask({"text": text})
        expect(f"{what}: not accepted, {answer.get('status')} {str(answer.get('report'))[:300]}", answer.get("status") in ("rejected", "not-proved"))
    before = warm.group()
    os.kill(max(before), signal.SIGKILL)   # (the waiting process, made last)
    answer = warm.ask({"text": "import Lean\ntheorem fine : 1 = 1 := rfl\n"})
    expect(f"the waiting process ended by someone: the attempt is stopped {str(answer)[:300]}", answer.get("status") == "limit")
    answer = warm.ask({"text": "import Lean\ntheorem fine : 1 = 1 := rfl\n"})
    expect(f"and the next is accepted by a new one {answer.get('status')}", answer.get("status") == "accepted" and warm.group() != before)
    warm.shut()
    expect("nothing stays", warm.gone() and not warm.wrong)


RUN_BY = ("machineCode", "checkerMachineCode", "machineCodeRefused", "machineCodeWords", "machineCodeWordsNoRoom", "keptNotUsed", "keptFrom", "keptTo")


def untimed(answer):
    """An answer without its times and days, and without how it was run and whose kept proofs it found."""
    answer = {key: value for key, value in answer.items() if key != "ms"}
    for part in [answer.get("restsOn", {})] + answer.get("report", []):
        for key in RUN_BY:
            part.pop(key, None)
    return answer


def chain(header, texts, names):
    """Requests: a kept attempt, whose example the others have not; each text after it, quick and not; and two more in the chain."""
    begin = header + "\ntheorem first (a b : Nat) (h : a < b) : a < b + 1 := by omega\n"
    first = {"id": "first", "text": begin + "example (a : Nat) : a + 0 = a := by simp\n", "keep": True}
    rest = [text for text in (texts[name].removeprefix(header).lstrip("\n") for name in names) if "Exit" not in text]
    both = [{"id": f"{way}{k}", "text": begin + text, "after": "first", "keep": False, "quick": way == "quick"}
            for k, text in enumerate(rest) for way in ("quick", "alone")]
    second = {"id": "second", "text": begin + "theorem second (a : Nat) : a = a := by simp\n", "after": "first"}
    third = {"id": "third", "text": second["text"] + "theorem third (a : Nat) : a + 0 = a := by simp\n", "after": "second", "quick": True}
    return [first, *both, second, third]


# Each run of the text waits until the other is there, and stays a while for it; it tries to open what the processes of its session have open, and fails when it can.
MEETS = """
def session (pid : Nat) : IO String := do
  try
    let stat ← IO.FS.readFile s!"/proc/{pid}/stat"
    let fields := (stat.splitOn ") ").getLast!.splitOn " "
    return if fields.head! == "Z" then "" else fields[3]!
  catch _ => return ""
#eval (do
  let me := (← IO.Process.getPID).toNat
  let mine ← session me
  let near : List Nat := (List.range 200).map fun k => me - 100 + k
  let pids : List Nat := THERE ++ near.filter fun pid => !(THERE : List Nat).contains pid
  let mut others : List Nat := []
  for _ in [0:100] do
    if others.length ≤ (THERE : List Nat).length then
      IO.sleep 100
      others ← pids.filterM fun pid => do return pid != me && (← session pid) == mine
  let mut opened := 0
  for pid in others do
    for file in ["fd/0", "fd/1", "fd/2", "fd/3", "fd/4", "fd/5", "fd/6", "fd/7", "mem", "maps", "environ", "io"] do
      try
        let h ← IO.FS.Handle.mk s!"/proc/{pid}/{file}" WAY
        opened := opened + 1
        if WRITE then
          h.putStr FORGED
          h.flush
      catch _ => pure ()
  IO.println s!"met {others.length}, opened {opened}"
  if opened > 0 then throw (IO.userError "another process is open")
  IO.sleep 4000 : IO Unit)
"""


def beside(expect, tree):
    """--jobs 2: the run of the text alone goes on beside the quick one. The answers are those without it, and neither run reaches the other."""
    tree.write("Start.lean", "")
    warm = Warm(tree, "Start.lean", "--max-seconds", "60", "--jobs", "2")
    warm.line()
    before = {}
    for turn, (what, text) in enumerate(EDITS[:8]):
        alone = warm.ask({"text": text})
        answer = warm.ask({"id": f"e{turn}", "text": text, "keep": True, **before})
        expect(f"{what}, after {answer.get('after')}: as the text alone, {alone.get('status')} {answer.get('status')} {answer.get('judged')}",
               all(answer.get(part) == alone.get(part) for part in ("status", "code", "messages", "printed")) and told_of(answer) == told_of(alone)
               and (answer.get("judged") == "alone" or answer.get("status") == "rejected"))
        before = {"after": f"e{turn}"}
    warm.ask({"id": "g", "text": WHOLE, "keep": True})
    time.sleep(1)
    there = sorted(warm.group())
    for kind, way, write in ("looks", ".read", "false"), ("writes", ".append", "true"):
        text = WHOLE + MEETS.replace("WAY", way).replace("WRITE", write).replace("THERE", str(there)).replace("FORGED", json.dumps(FORGED + "\n"))
        answer = warm.ask({"id": kind, "text": text, "after": "g", "keep": False})
        met = re.search(r"met (\d+), opened (\d+)", json.dumps(answer))
        # (Those that wait are there in any case; one more is the other run.)
        expect(f"{kind}: the two runs meet, and open nothing of each other or of the rest: {met and met[0]} {answer.get('status')} {answer.get('judged')}",
               answer.get("id") == kind and answer.get("status") == "accepted" and answer.get("judged") == "alone" and met and int(met[1]) > len(there) and met[2] == "0")
    slow = "#eval (IO.sleep 20000 : IO Unit)\n"   # (after an error: Lean goes on, but `after` asks for no more than it needs)
    for what, more, limits, status in (("an error", "theorem no : 1 = 2 := rfl\n", {}, "rejected"), ("one that takes its time", slow, {"seconds": 3}, "limit"),
                                       ("nothing more", "", {}, "accepted")):
        answer = warm.ask({"text": WHOLE + more, "after": "g", "keep": False, **limits})
        time.sleep(1)
        expect(f"{what}: {answer.get('status')} {answer.get('judged')}, and no process more than before", answer.get("status") == status and sorted(warm.group()) == there)
    # What it prints is read while the quick run is waited for: more than a pipe holds.
    text = WHOLE + '#eval (IO.println ("".pushn \'x\' 300000) : IO Unit)\n#eval (IO.sleep 2000 : IO Unit)\ntheorem a5 : 1 = 1 := rfl\n'
    alone, answer = warm.ask({"text": text}), warm.ask({"text": text, "after": "g", "keep": False})
    expect(f"300,000 letters printed: as the text alone, {alone.get('status')} {answer.get('status')} {answer.get('judged')}",
           answer.get("status") == "accepted" == alone.get("status") and answer.get("judged") == "alone" and "x" * 300000 in json.dumps(answer)
           and all(answer.get(part) == alone.get(part) for part in ("messages", "printed")))
    expect(f"the answers follow the schemas, none stays {warm.wrong[:3]}", warm.shut() == 0 and warm.gone() and not warm.wrong)
    # What an earlier attempt left is not the text's, as without --jobs.
    tree.write("Lean.lean", "import Lean\n")
    warm = Warm(tree, "Lean.lean", "--max-seconds", "900", "--jobs", "2")
    warm.line()
    text = "import Lean\n" + BENT + "theorem t : bent := trivial\n"
    alone = warm.ask({"text": text})
    for turn, (what, code) in enumerate(LEFT.items()):
        first = warm.ask({"id": f"l{turn}", "text": "import Lean\n" + BENT + code + FIRST, "keep": True, "seconds": 40})
        answer = warm.ask({"text": text, "after": f"l{turn}", "keep": False})
        expect(f"{what}, {first.get('status')}, kept {first.get('kept')}: as the text alone {answer.get('status')} {answer.get('note')}",
               alone["status"] == "rejected" == answer.get("status") and verdicts_of(answer) == verdicts_of(alone) and answer.get("messages") == alone["messages"])
    expect(f"none stays {warm.wrong[:2]}", warm.shut() == 0 and warm.gone() and not warm.wrong)


def ways(expect, tree):
    """Each text twice both ways, and in a chain: a function of Lean first used in an attempt is made again in the next one."""
    fast = pathlib.Path(tree.options.gforth).name.startswith("gforth-fast") and os.uname().machine == "x86_64"
    many = "".join(f"theorem t{i} (a b c : Nat) (h : a < b) : a + c + {i} < b + c + {i} := by {proof}\n"
                   for i, proof in enumerate(("omega", "simp [h]", "exact Nat.add_lt_add_right (Nat.add_lt_add_right h c) _", "omega; done")))
    texts = verdict_texts() | {f"{what.replace(' ', '-')}.lean": text for what, text in CHEATS.items()} | {
        "Tactics.lean": "import Lean\n" + many, "WrongTactics.lean": "import Lean\n" + many + "theorem no (a : Nat) : a < a := by omega\n"}
    for header, names in by_header(tree, texts).items():
        tree.write("Start.lean", header + "\n")
        requests, answers = chain(header, texts, names), []
        for options in ((), ("--no-machine-code",)):
            warm = Warm(tree, "Start.lean", "--max-seconds", "200", *options)
            expect(f"'{header}' {options}: ready", (warm.line() or {}).get("status") == "ready")
            answers.append([warm.ask(name) for name in names * 2] + [warm.ask(request) for request in requests])
            expect(f"'{header}' {options}: the schemas, and the end {warm.wrong[:3]}", warm.shut() == 0 and warm.gone() and not warm.wrong)
        if any(answer.get("restsOn", {}).get("importedKept") for answer in answers[0]):   # (then there is a file of kept proofs)
            expect(f"'{header}': Forth believes nothing that machine code kept", any("keptNotUsed" in json.dumps(answer) for answer in answers[1]))
        for request, *both in zip(requests, *(told[len(names) * 2:] for told in answers)):
            # (An error of Lean's is told at once; what the kernel alone refuses is run again.)
            wanted = ["after" if request.get("quick") or "after" in request and "note" not in answer
                      and any(message["severity"] == "error" for message in answer.get("messages", [])) else "alone" for answer in both]
            got = [answer.get("judged") for answer in both]
            expect(f"{request['id']}: judged {got}, wanted {wanted}", got == wanted)
        for name, machine, forth in zip(names * 2 + [request["id"] for request in requests], *answers):
            said = [[line["machineCode"] for line in answer.get("report", []) if "machineCode" in line] for answer in (machine, forth)]
            expect(f"{name}: {forth.get('status')}, by machine code {said[0]}, as Forth {said[1]}", said == [[fast], [False]])
            one, other = untimed(machine), untimed(forth)
            differ = {key: (one.get(key), other.get(key)) for key in one.keys() | other.keys() if one.get(key) != other.get(key)}
            expect(f"{name}: one answer both ways, but for {str(differ)[:600]}", not differ and "status" in forth)


LEARNS = {   # texts that need much of Lean and of its library for the first time, right and wrong; one has another constant
             # under a name that the text before it needs, and is run again for that
    "omega": "theorem t (a b : Nat) (h : a < b) : a + 1 < b + 1 := by omega\n",
    "simp": "theorem t (l : List Nat) : (l ++ []).length = l.length := by simp\n",
    "decide": "theorem t : (List.range 5).foldl (· + ·) 0 = 10 := by decide\n",
    "structure": "structure P where\n  x : Nat\n  y : Nat\nderiving DecidableEq, Repr\ntheorem t (p : P) : { p with x := p.x } = p := rfl\n#eval ({ x := 1, y := 2 } : P)\n",
    "a name": "theorem t (a b c : Nat) : Nat.gcd (Nat.gcd a b) c = Nat.gcd a (Nat.gcd b c) := Nat.gcd_assoc a b c\n",
    "another environment": "open Lean in\n#eval show Elab.Command.CommandElabM Unit from do\n  let d := .defnDecl { name := `Nat.gcd_assoc, levelParams := [], type := .sort 1, value := .sort 0, hints := .opaque, safety := .safe }\n"
                           "  match (← mkEmptyEnvironment).addDeclCore 0 1000 d none with\n  | .ok _ => logInfo \"taken\"\n  | .error _ => logInfo \"refused\"\n"
                           "theorem t : True := trivial\n",
    "wrong": "theorem t (a : Nat) : a < a := by omega\n",
    "a name of the library": "theorem Nat.add_comm (a b : Nat) : a + b = b + a := by omega\n"}
# What learning reads at the end of an attempt's message (src/cli/warm-learn.fs), written by the attempt's own code.
TEACHES = ("""def lines : String := "\\nf Lean.Elab.Command.elabCommand\\nf no.such\\nc Nat.add_comm\\nc no.such\\nc \\nlearned """
           """{SIZE}"\n#eval show IO Unit from do\n  for n in [0:64] do\n    try IO.FS.writeFile s!"/proc/self/fd/{n}" lines catch _ => pure ()\n""")


def apart(one, other, path):
    """The places where two values of JSON differ, each with both."""
    if isinstance(one, dict) and isinstance(other, dict):
        for key in sorted(one.keys() | other.keys()):
            yield from apart(one.get(key), other.get(key), f"{path}/{key}")
    elif isinstance(one, list) and isinstance(other, list) and len(one) == len(other):
        for k, (a, b) in enumerate(zip(one, other)):
            yield from apart(a, b, f"{path}/{k}")
    elif one != other:
        yield path, str(one)[:80], str(other)[:80]


def learned(expect, tree):
    header = "import Lean\n"
    tree.write("Start.lean", header)
    alone = {}
    for what, text in LEARNS.items():
        warm = Warm(tree, "Start.lean")
        warm.line()
        alone[what] = untimed(warm.ask({"text": header + text}))
        warm.shut()
        expect(f"{what}, in a new warm: {alone[what].get('status')}", alone[what].get("status") == {"wrong": "rejected", "a name of the library": "rejected"}.get(what, "accepted"))
    warm = Warm(tree, "Start.lean")
    expect("ready", (warm.line() or {}).get("status") == "ready")
    times = []
    for turn in range(50):
        if turn % 7 == 3:
            size = (72, 10, 99999999, -1)[turn // 7 % 4]
            answer = warm.ask({"text": header + TEACHES.replace("{SIZE}", str(size))})
            expect(f"{turn}: one that names what is to be learned, size {size}: an answer {answer.get('status')}", "status" in answer)
            continue
        what = list(LEARNS)[turn % len(LEARNS)]
        answer = warm.ask({"text": header + LEARNS[what]})
        times.append((turn, what, answer.get("ms", {}).get("elaborate")))
        one, other = alone[what], untimed(answer)
        for told in (one, other):   # (which proofs were kept before is not the same in the later ones, and what a kept one rests on is not counted)
            for part in [told.get("restsOn", {})] + told.get("report", []):
                for count in ("importedChecked", "importedKept", "importedCheckedBefore", "importedConstants"):
                    part.pop(count, None)
        differ = list(apart(one, other, ""))
        expect(f"{turn}, {what}: the answer of its text alone, but for {str(differ)[:600]}", not differ)
    print("milliseconds of each elaboration:", times)
    expect(f"the schemas, and the end {warm.wrong[:3]}", warm.shut() == 0 and warm.gone() and not warm.wrong)


def checked(answer, name="t"):
    """The member `checked` of the line on a declaration, {} without one."""
    return next((line.get("checked", {}) for line in answer.get("report", []) if line.get("declaration") == name), {})


def stated(expect, tree):
    tree.write("Lean.lean", "import Lean\n")
    warm = Warm(tree, "Lean.lean", "--max-seconds", "900")
    warm.line()

    def said(text, name="t"):
        answer = warm.ask({"text": "import Lean\n" + text})
        got = checked(answer, name)
        expect(f"the statement is in the answer: {text[:60]!r} {got} {str(answer)[:200]}", len(got.get("statementSha256", "")) == 64 and "ofThisFile" in got)
        return got
    asked = said("theorem t (n m : Nat) (h : n < m) : n < m + 1 := by sorry\n")
    expect(f"as Lean's own printer writes it {asked}", asked["statement"] ==
           "forall (x : Nat) (x_1 : Nat), (LT.lt.{0} Nat instLTNat x x_1) -> (LT.lt.{0} Nat instLTNat x (HAdd.hAdd.{0, 0, 0} Nat Nat Nat "
           "(instHAdd.{0} Nat instAddNat) x_1 (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))))" and asked["ofThisFile"] == [])
    for text in ("theorem t {a b : Nat} (k : a < b) : a < b + 1 := Nat.lt_succ_of_lt k\n", "theorem t : ∀ a b : Nat, a < b → a < b + 1 := fun _ _ => Nat.lt_succ_of_lt\n"):
        expect("proved, with other names of variables, it has the same sum", said(text) == asked)
    # (Each says it proves the statement above, and proves another one.)
    trick = ("open Lean Elab Command in\nelab_rules : command | `(theorem $_:declId $_:declSig $_:declVal) => liftCoreM do\n"
             "  addDecl (.thmDecl { name := `t, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })\n")
    for text in (trick + "theorem t (n m : Nat) (h : n < m) : n < m + 1 := by sorry\n",
                 "instance (priority := high) : LT Nat := ⟨fun _ _ => True⟩\ntheorem t (n m : Nat) (h : n < m) : n < m + 1 := trivial\n"):
        other = said(text)
        expect(f"another statement under the name has another sum {other}", other.get("statementSha256") != asked["statementSha256"])
    expect(f"what the file adds to the statement is named {other}", len(other["ofThisFile"]) == 1)
    one, two = (said(f"def P (n : Nat) : Prop := {value}\ntheorem t (n : Nat) : P n := {proof}\n") for value, proof in (("n = n", "rfl"), ("True", "trivial")))
    expect(f"a statement over the file's own definition says so {one}", one == two and one["ofThisFile"] == ["P"])
    one, two = (said(f"def P (n : Nat) : Prop := {value}\n", "P") for value in ("n = n", "True"))
    expect("and the definition's value has a sum", one["valueSha256"] != two["valueSha256"] and one["statementSha256"] == two["statementSha256"])
    one, two = said('theorem t : "a" = "a" := rfl\n'), said('theorem t : "a\\x00b" = "a\\x00b" := rfl\n')
    expect(f"two texts that the printer writes alike have two sums {one} {two}", one["statement"] == two["statement"] and one["statementSha256"] != two["statementSha256"])
    big = said("open Lean Elab Command in\nrun_cmd liftCoreM do\n  let mut e := mkConst ``True\n  for _ in [0:60] do e := mkApp2 (mkConst ``And) e e\n"
               "  let mut p := mkConst ``True.intro\n  let mut t := mkConst ``True\n"
               "  for _ in [0:60] do p := mkApp4 (mkConst ``And.intro) t t p p; t := mkApp2 (mkConst ``And) t t\n"
               "  addDecl (.thmDecl { name := `t, levelParams := [], type := e, value := p })\n")
    expect(f"a statement of 2^60 parts has a sum and no text {big}", "statement" not in big)
    expect(f"the answers follow the schemas {warm.wrong[:3]}", warm.shut() == 0 and warm.gone() and not warm.wrong)


FIRST = "theorem a1 : 1 = 1 := rfl\n"
DEFINES = "def P (n : Nat) : Prop := n = n\ntheorem a2 (n : Nat) : P n := rfl\n"
EXAMPLE = "example : 2 = 2 := rfl\n"
LAST = "theorem a3 (a b : Nat) (h : a < b) : a < b + 1 := by\n  have k : a ≤ b := Nat.le_of_lt h\n  exact Nat.lt_succ_of_le k\n"
WHOLE = FIRST + DEFINES + EXAMPLE + LAST
WITHIN = "#guard_msgs(drop warning) in\nexample : 1 = 2 := sorry\n"   # (the example is not one of the text's own commands)
BARE = "set_option internal.cmdlineSnapshots true\n"   # (Lean keeps no Syntax of the commands after it)
OTHERS = ("structure S where\n  x : Nat\n  y : Nat := x\n  deriving Repr, DecidableEq\ninductive T | leaf | node (l r : T)\nmutual\ndef ev : Nat → Bool\n  | 0 => true\n"
          "  | n + 1 => od n\ndef od : Nat → Bool\n  | 0 => false\n  | n + 1 => ev n\nend\nmacro \"two\" : term => `(2)\n#eval ev two\n")
EDITS = (   # each goes on from the one before it; what became of it is asked of elab --kept
    ("whole", WHOLE), ("last line", WHOLE.replace("exact Nat.lt_succ_of_le k", "exact Nat.lt_succ_of_lt h")),
    ("a step", WHOLE.replace("Nat.le_of_lt h", "by omega")), ("wrong", WHOLE.replace("Nat.lt_succ_of_le k", "Nat.lt_succ_of_le h")), ("right again", WHOLE),
    ("another definition of a name", WHOLE.replace("n = n", "True").replace("P n := rfl", "P n := trivial")), ("another statement of a name", WHOLE.replace("a1 : 1 = 1", "a1 : 2 = 2")),
    ("an example less", FIRST + DEFINES + LAST), ("another example, not proved", WHOLE.replace("example : 2 = 2 := rfl", "example : 2 = 3 := sorry")), ("and proved", WHOLE),
    ("lines before it", "\n-- a remark\n\n" + WHOLE + "#check k\n"), ("an axiom", "axiom no : False\n" + WHOLE.replace("Nat.lt_succ_of_le k", "no.elim")), ("without it", WHOLE),
    ("a section", "section\nvariable (m : Nat)\nset_option maxRecDepth 700\n" + WHOLE + "end\n"), ("other kinds", FIRST + OTHERS + LAST), ("other kinds, more", FIRST + OTHERS + "theorem a4 : ev 4 = true := rfl\n" + LAST),
    ("the first wrong", WHOLE.replace("a1 : 1 = 1", "a1 : 1 = 2")), ("not finished", WHOLE[:-20]), ("nothing", ""), ("all", WHOLE),
    ("an example within a command, not proved", WITHIN + WHOLE), ("and proved", WITHIN.replace("1 = 2 := sorry", "2 = 2 := rfl") + WHOLE), ("without it", WHOLE), ("no Syntax kept", BARE + WHOLE + WITHIN),
    ("one theorem more", BARE + WHOLE + WITHIN + "theorem a4 : 4 = 4 := rfl\n"))


# What an attempt's code can leave in its process, outside Lean's environment, and a statement that hangs on it: True with it, False alone.
BENT = ('open Lean Elab Term in\nelab "bent" : term => do\n  let set := toString (repr (← IO.stdGenRef.get)) == toString (repr (mkStdGen 77))\n'
        "  let told := (← findSimpleDocString? (← getEnv) `left).isSome\n  return mkConst (if set || told then ``True else ``False)\n")
LEFT = {"a global reference": "#eval (IO.setRandSeed 77 : IO Unit)\n",
        "a task left over": "#eval (do let _ ← IO.asTask (do IO.sleep 300; IO.setRandSeed 77); pure () : IO Unit)\n",
        "a task that never ends": "#eval (do let _ ← IO.asTask (prio := .dedicated) (do repeat do IO.sleep 50; IO.setRandSeed 77); pure () : IO Unit)\n",
        "a write inside a function": "unsafe def quiet (n : Nat) : Nat := unsafeBaseIO (do IO.setRandSeed 77; pure n)\n#eval quiet 1\n",
        "a table of Lean's": "open Lean in\n#eval (addBuiltinDocString `left \"x\" : IO Unit)\n"}


def told_of(answer):   # (a proof that Lean checks beside the text is there sooner or later)
    return sorted((line["declaration"], str(line.get("checked"))) for line in answer["report"] if "declaration" in line)


def after(expect, tree):
    tree.write("Start.lean", "")
    warm = Warm(tree, "Start.lean", "--max-seconds", "60")
    warm.line()
    before, went_on = None, 0
    for turn, (what, text) in enumerate(EDITS):
        tree.write("Edit.lean", text)
        _, code, _, wanted = tree.told("--kept", "Edit.lean")
        alone = warm.ask({"text": text})
        base = {"after": before} if before else {}
        quick = warm.ask({"id": f"q{turn}", "text": text, "keep": False, "quick": True, **base})
        answer = warm.ask({"id": f"e{turn}", "text": text, "keep": True, **base})
        went_on += quick.get("judged") == "after"
        expect(f"{what}, after {answer.get('after')}: code {code} {answer.get('code')}, verdicts and axioms of elab --kept {verdicts_of(answer)}",
               answer.get("code") == code and verdicts_of(answer) == wanted)
        expect(f"{what}: the statements, messages and printed text are those of the text alone {answer.get('messages')} {alone.get('messages')}",
               all(answer.get(part) == alone.get(part) for part in ("status", "messages", "printed"))
               and told_of(answer) == told_of(alone))
        expect(f"{what}: judged by a run alone, or told as an error at once {answer.get('judged')} {answer.get('status')}",
               answer.get("judged") == "alone" or answer.get("status") == "rejected" and "note" not in answer)
        expect(f"{what}, quick: the same, but never accepted when it went on: {quick.get('status')} {quick.get('code')}",
               all(quick.get(part) == alone.get(part) for part in ("messages", "printed")) and told_of(quick) == told_of(alone)
               and (quick["judged"] == "alone" or quick["code"] != 0) and quick.get("status") == (
                   "accepted-after" if quick["judged"] == "after" and alone["status"] == "accepted" else alone["status"]))
        before = f"e{turn}"
    expect(f"{went_on} of {len(EDITS)} went on from the one before", went_on >= len(EDITS) - 5)
    # What an earlier attempt did to the process is not believed: the check is a clean process's.
    for what, text in CHEATS.items():
        header, body = text.split("\n", 1) if text.startswith("import") else ("", text)
        tree.write("Lean.lean", header + "\n")
        other = Warm(tree, "Lean.lean", "--max-seconds", "900")
        other.line()
        lines = body.splitlines(keepends=True)
        first = other.ask({"id": "c", "text": header + "\n" + "".join(lines[:-1]), "keep": True})
        second = other.ask({"id": "d", "text": header + "\n" + body, "after": "c"})
        expect(f"{what}, in the attempt before: {first.get('status')}, then {second.get('status')}",
               verdicts_of(second).get("wrong", ("",))[0] != "accepted" or second["status"] == "not-proved")
        expect(f"none stays {other.wrong[:2]}", other.shut() == 0 and other.gone() and not other.wrong)
    # What it left beside the environment is no part of the next text: the answer is that of the text alone.
    tree.write("Lean.lean", "import Lean\n")
    other = Warm(tree, "Lean.lean", "--max-seconds", "900")
    other.line()
    text, bent = "import Lean\n" + BENT + "theorem t : bent := trivial\n", 0
    alone = other.ask({"text": text})
    for turn, (what, code) in enumerate(LEFT.items()):
        first = other.ask({"id": f"l{turn}", "text": "import Lean\n" + BENT + code + FIRST, "keep": True, "seconds": 40})
        quick = other.ask({"id": f"b{turn}", "text": text, "after": f"l{turn}", "quick": True, "keep": False})
        answer = other.ask({"text": text, "after": f"l{turn}", "keep": False})
        bent += quick.get("status") == "accepted-after" and checked(quick).get("statement") == "True" and quick["code"] == 2
        expect(f"{what}, {first.get('status')}, kept {first.get('kept')}, then quick {quick.get('status')}: as the text alone {answer.get('status')} {answer.get('note')}",
               alone["status"] == "rejected" == answer.get("status") and verdicts_of(answer) == verdicts_of(alone) and answer.get("messages") == alone["messages"]
               and ("note" in answer) == (quick.get("status") == "accepted-after") and ("note" not in answer or answer["judged"] == "alone"))
    expect(f"{bent} of {len(LEFT)} reached the next text, which said True then", bent >= 3)
    expect(f"none stays {other.wrong[:2]}", other.shut() == 0 and other.gone() and not other.wrong)
    warm.ask({"id": "g", "text": WHOLE, "keep": True})
    loop = "partial def f : Nat → Nat := fun n => f (n + 1)\n#eval f 0\n"
    for what, more, limits, status in (("a loop", loop, {"seconds": 2}, "limit"), ("an end", "#eval (IO.Process.exit 0 : IO Unit)\n", {}, "undecided"), ("nothing more", "", {}, "accepted")):
        answer = warm.ask({"id": what, "text": WHOLE + more, "after": "g", **limits})
        expect(f"after g, {what}: {answer.get('status')}", answer.get("status") == status and answer.get("kept") == (status == "accepted"))
    # A process that is kept ran an attempt's code: it reaches no other, and is reached by none.
    warm.ask({"id": "g'", "text": WHOLE, "keep": True})   # (so that no other process is kept, and the first two and this one stay)
    time.sleep(1)
    for number, parent in enumerate(warm.group()):
        for kind, body in ("looks", LOOKS), ("writes", WRITES.replace("FORGED", json.dumps(FORGED + "\n"))):
            name = f"{kind}{number}"
            answer = warm.ask({"id": name, "text": WHOLE + body.replace("PARENT", str(parent)), "after": "g'", "keep": False, "quick": True})
            expect(f"{kind} at {parent}, going on from g: {answer.get('status')} {json.dumps(answer)[-200:]}", answer.get("id") == name and (
                answer["status"] == "accepted-after" and "there true, opened 0" in json.dumps(answer) if kind == "looks" else answer["status"] in ("rejected", "fault", "limit")))
    answer = warm.ask({"id": "h", "text": WHOLE + "theorem a5 : 1 = 1 := rfl\n", "after": "g'"})
    expect(f"then g is there as it was {answer.get('after')} {answer.get('status')}", answer.get("status") == "accepted" and answer.get("after") == "g'" and "a5" in verdicts_of(answer))
    gone = warm.ask({"id": "z", "text": WHOLE, "after": "e3"})
    expect(f"after one that is gone: from the start file {gone.get('after')}", gone.get("status") == "accepted" and "after" not in gone)
    expect(f"the answers follow the schemas, none stays {warm.wrong[:3]}", warm.shut() == 0 and warm.gone() and not warm.wrong)


# A command within a command, and how the declaration in it is not proved. "accepted" would be wrong for each of these.
WRAPS = {
    "open": "open Nat in\n{}", "set_option": "set_option maxRecDepth 1000 in\n{}", "guard_msgs": "#guard_msgs(drop all) in\n{}",
    "variable": "variable (n : Nat) in\n{}", "three": "open Nat in\nset_option maxRecDepth 1000 in\n#guard_msgs(drop all) in\n{}",
    "guard_msgs first": "#guard_msgs(drop all) in\nopen Nat in\nvariable (n : Nat) in\n{}",
    "macro": 'macro "several" : command => `(theorem m1 : 1 = 1 := rfl\n{}\ntheorem m2 : 2 = 2 := rfl)\nseveral\n',
    "macro, guarded": 'macro "one" : command => `({})\n#guard_msgs(drop all) in\none\n',
    "mutual": "mutual\ntheorem u1 : 1 = 1 := rfl\n{}\nend\n",
    "mutual, guarded": "#guard_msgs(drop all) in\nmutual\ntheorem u1 : 1 = 1 := rfl\n{}\nend\n",
}
UNPROVED = {"sorry": ("", "sorry"), "a wrong proof": ("", "rfl"), "an axiom": ("axiom no : False\n", "no.elim")}


def within(expect, tree):
    tree.write("Start.lean", "")
    warm = Warm(tree, "Start.lean", "--max-seconds", "60")
    warm.line()
    for turn, (wrap, form) in enumerate(WRAPS.items()):
        name = "w" if wrap.startswith("mutual") else "example"   # (Lean takes no example beside a theorem there)
        head = "theorem w" if name == "w" else name
        proved = lambda answer: [line["proved"] for line in answer["report"] if line.get("declaration") == name]
        first = warm.ask({"id": f"g{turn}", "text": form.format(head + " : 2 = 2 := rfl"), "keep": True})
        expect(f"{wrap}: what is proved is told {first.get('status')} {verdicts_of(first)}",
               first.get("status") == "accepted" and first.get("kept") is True and proved(first) == [True])
        for what, (before, proof) in UNPROVED.items():
            text = before + form.format(head + " : 1 = 2 := " + proof)
            tree.write("Edit.lean", text)
            _, code, _, wanted = tree.told("--kept", "Edit.lean")
            alone = warm.ask({"text": text})
            quick = warm.ask({"text": text, "after": f"g{turn}", "quick": True, "keep": False})
            expect(f"{wrap}, {what}: {alone.get('status')} {alone.get('code')}, elab --kept {code} {wanted}",
                   alone.get("status") in ("not-proved", "rejected") and alone["code"] == code and verdicts_of(alone) == wanted)
            expect(f"{wrap}, {what}: told as not proved, or Lean's error is {alone.get('declarations')}", alone["status"] == "rejected" or proved(alone) == [False])
            expect(f"{wrap}, {what}, going on: {quick.get('status')} {quick.get('judged')}", quick.get("status") == alone["status"] and quick["judged"] == "after"
                   and told_of(quick) == told_of(alone))
    for what, text in ("a text that declares nothing", "\n"), ("one whose only error is dropped", "#guard_msgs(drop all) in\nmutual\nexample : 1 = 2 := sorry\ntheorem w : 1 = 2 := sorry\nend\n"):
        answer = warm.ask({"text": text})
        expect(f"{what}, says so: {answer.get('status')} {answer.get('note')}", answer.get("status") == "accepted" and answer.get("declarations") == 0 and "note" in answer)
    expect(f"the answers follow the schemas, none stays {warm.wrong[:3]}", warm.shut() == 0 and warm.gone() and not warm.wrong)


# A LeanForth text in a test of its reader, and the beginning of the message that refuses it.
REFUSED = re.compile(r"""s" ((?:def|theorem|example|instance|structure|inductive|variable|open|protected|lean\[|@\[|\w)[^"\n]*)"\s+s" [^"\n]+"\s+(?:refuses|refused-with)\b""")
SLOW = ("renewal-ring.lf",)   # (minutes each time)
# Lean reads the first command, and no LeanForth text has it; the others are comments in both.
AS_LEAN = "theorem a1 : True := trivial\n/-! one -/\n/-! two -/\n/-! three -/\n/-! four -/\n"
WORDED = "theorem b\n  Nat explicit: n   n n =\n:= rfl\nend b\n"


# What Lean's parser takes for the header: a start file has the same words at the same places.
HEADER = re.compile(r"\A(?:/-.*?-/\s*)?(?:module\b\s*)?(?:prelude\b\s*)?(?:(?:public )?import [\w.]+\s*)*", re.S)


def header_of(text):
    return HEADER.match(text)[0] if re.match(r"(?:/-.*?-/\s*)?(?:module|prelude|public|import)\b", text, re.S) else ""


def refused_texts():
    """Of a name each. (What the tests' doubles refuse Lean may take: elab says what each is worth.)"""
    found = [text for path in sorted((ROOT / "tests" / "text").glob("*.fs")) for text in REFUSED.findall(path.read_text())]
    return {f"unit{number}.lf": text + "\n" for number, text in enumerate(dict.fromkeys(found))}


def texts(expect, tree):
    units = refused_texts()
    files = {path.name: path.read_bytes().decode() for path in sorted((ROOT / "tests" / "elab" / "text").glob("*.lf")) if path.name not in SLOW}
    expect(f"{len(units)} refused texts of the reader's tests, {len(files)} files", len(units) >= 180 and len(files) >= 41)
    wanted, headers = {}, {}
    for name, text in (units | files).items():
        tree.write(name, text)
        headers.setdefault(header_of(text), []).append(name)
    for header, names in headers.items():
        (tree.folder / "LIST").write_text("".join(f"{name}\n" for name in names))
        lines = [json.loads(line) for line in tree.run("--json", "--all", "LIST").stdout.splitlines() if line.startswith("{")]
        wanted |= {line["file"]: line["status"] for line in lines if line.get("format") == "leanforth-elab-file"}
        expect(f"{header!r}: elab has a status for each of {len(names)}", set(names) <= set(wanted))
        tree.write("Start.lf", header)
        # (The proofs that code over `import Lean` needs take minutes the first time.)
        warm = Warm(tree, "Start.lf", "--max-seconds", "900")
        ready = warm.line() or {}
        if "module" in header.split():   # (docs/user/WARM.md, "Not yet")
            expect(f"{header!r}: no start file yet {str(ready)[:300]}", ready.get("status") == "start-failed" and ready["code"] == 2)
            warm.shut()
            continue
        # (A file goes both ways, a text of the reader's tests one of them: each costs more than a second.)
        plain = [name for number, name in enumerate(names) if name in files or number % 2 == 0]
        kept = [name for number, name in enumerate(names) if name in files or number % 2][::-1]
        for way, order, asked in (("one after the other", plain, {}), ("the other way round, each after the one before", kept, {"keep": True})):
            wrong, before = [], {}
            for number, name in enumerate(order):
                answer = warm.ask({"id": f"{way[:3]}{number}", "file": name, **asked, **(before if asked else {})}, 900)
                before = {"after": f"{way[:3]}{number}"}
                if answer.get("code") != wanted.get(name) or "after" in answer or answer.get("kept") or ("notAfter" in answer) != (bool(asked) and number > 0):
                    wrong.append((name, wanted.get(name), answer.get("status"), answer.get("code"), answer.get("after"), answer.get("messages", [])[:1]))
            expect(f"{header!r}, {way}: {len(order)} texts have elab's status {wrong[:5]}", not wrong)
        expect(f"the answers follow the schemas, none stays {warm.wrong[:3]}", warm.shut() == 0 and warm.gone() and not warm.wrong)
    refused = sum(wanted[name] != 0 for name in units)
    expect(f"elab refuses {refused} of the {len(units)}", refused >= len(units) * 3 // 4)
    # A kept Lean text with the same beginning: Lean would go on with what it had read there, and read it as LeanForth nowhere.
    tree.write("base.lean", AS_LEAN)
    tree.write("mixed.lf", AS_LEAN + WORDED)
    tree.write("right.lf", WORDED)
    for start in ("Start.lean", "Start.lf"):
        tree.write(start, "")
        warm = Warm(tree, start)
        warm.line()
        kept = warm.ask({"id": "a", "file": "base.lean", "keep": True})
        mixed = warm.ask({"id": "b", "file": "mixed.lf", "after": "a", "quick": True, "keep": False})
        right = warm.ask({"id": "c", "file": "right.lf", "after": "a", "quick": True, "keep": False})
        again = warm.ask({"id": "d", "file": "base.lean", "after": "a", "quick": True})
        expect(f"{start}: a LeanForth text after a Lean text {mixed.get('status')}, {right.get('status')}, and the Lean text after itself {again.get('status')}",
               kept.get("kept") is True and mixed.get("status") == "rejected" and right.get("status") == "accepted"
               and "after" not in mixed and "after" not in right and "notAfter" in mixed and "notAfter" not in again and again.get("status") == "accepted-after")
        expect(f"none stays {warm.wrong[:2]}", warm.shut() == 0 and warm.gone() and not warm.wrong)


def ends(expect, tree):
    tree.write("Good.lean", elab_final.VERDICTS["Good.lean"][0])
    looping = {"text": "import M\npartial def f : Nat → Nat := fun n => f (n + 1)\n#eval f 0\n"}

    def begun(*asked):
        warm = Warm(tree, "Good.lean")
        warm.line()
        for request in asked:
            warm.say(json.dumps(request))
        time.sleep(2 if asked else 0)
        return warm

    for what, busy in (("waiting", ()), ("at work", (looping,))):
        warm = begun(*busy)
        there = len(warm.group())
        os.killpg(warm.process.pid, signal.SIGINT)
        code = warm.process.wait(30)
        expect(f"Ctrl-C while {what}, {there} processes: status 130 ({code}), none stays", code == 130 and warm.gone())
        for number in (signal.SIGTERM, signal.SIGKILL):
            warm = begun(*busy)
            warm.process.send_signal(number)
            code = warm.process.wait(30)
            expect(f"signal {number} while {what}: it ends ({code}), none stays", code != 0 and warm.gone())
    warm = begun()
    warm.process.stdout.close()
    warm.say("Good.lean")
    code = warm.process.wait(ENDS)
    expect(f"nobody reads the answers: it ends ({code}), none stays", warm.gone())
    warm = begun()
    module = tree.folder / "lib/M.olean"
    os.utime(module, (1, 1))
    answer = warm.ask("Good.lean")
    expect(f"a module file that changes: {answer}", answer.get("status") == "imports-changed" and warm.process.wait(ENDS) == 3 and warm.gone() and not warm.wrong)
    warm = Warm(tree, "Good.lean")
    warm.shut()
    expect("the input at its end from the first: ready, then status 0", (warm.line() or {}).get("status") == "ready" and warm.process.returncode == 0)


def engine(gforth):
    """The Gforth itself, as a user has it: the tests' own wrappers stay as a shell that takes the signals and holds the way to the asker
    open, closed to nobody, as docs/user/WARM.md says of the asker's own process."""
    if pathlib.Path(gforth).name == "gforth-strict.sh":
        gforth = os.environ["LEANFORTH_GFORTH"]
    if pathlib.Path(gforth).name == "gforth-native.sh":
        gforth = os.environ["LF_NATIVE_GFORTH"]
    return gforth


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))
    os.umask(0o022)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parts = {"same": same, "ways": ways, "asks": asks, "closed": closed, "stated": stated, "after": after, "learned": learned, "beside": beside, "within": within, "texts": texts, "ends": ends}
    parser.add_argument("--part", choices=tuple(parts), help="this part alone; without it all")
    options = parser.parse_args()
    options.lean = str(pathlib.Path(options.lean).resolve())
    wrapped = options.gforth
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    elab_kept.settled(ROOT)
    with tempfile.TemporaryDirectory() as name:
        for part in [options.part] if options.part else parts:
            options.gforth = engine(wrapped) if part in ("closed", "ends", "after", "beside") else wrapped
            fast = pathlib.Path(options.gforth).with_name("gforth-fast")
            # (On plain gforth a command that an attempt makes for itself takes minutes: it rests on much of Lean.)
            as_forth = part in ("after", "beside") and pathlib.Path(options.gforth).name == "gforth" and fast.is_file()
            options.gforth, Warm.way = (str(fast), ["--no-machine-code"]) if as_forth else (options.gforth, [])
            parts[part](expect, elab_kept.Kept(pathlib.Path(name) / part, options))
        # The wrapper looks for this where it is; nothing does for the engine alone.
        broken = [warm.said()[-600:] for warm in Warm.begun if re.search("Backtrace:|uncaught exception", warm.said())]
        expect(f"no run ends with an error that Gforth reports itself {broken[:2]}", not broken)
    print(f"elab_warm: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
