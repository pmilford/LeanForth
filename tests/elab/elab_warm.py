#!/usr/bin/env python3
"""bin/leanforth warm: one attempt after the other over imports loaded once (docs/user/WARM.md; make test-elab-warm SEED=DIR).

  python3 tests/elab/elab_warm.py --seeds DIR --lean LEAN --gforth GFORTH [--part same|asks|closed|ends]

same: an attempt's verdicts, axioms and code are those of elab --kept with the file, also after bad attempts.
asks: requests that are wrong or of every kind, limits of time and memory, another header, a start file that fails.
closed: an attempt's code tries to answer in the command's place, to reach the next attempt or the kept proofs, to stop it.
ends: the end of the input, Ctrl-C, a signal, an asker that is gone, a module file that changes: no process stays behind."""
import argparse
import hashlib
import json
import os
import pathlib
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

SCHEMA = schema_subset.Validator(json.loads((ROOT / "schemas" / "warm-0.1.schema.json").read_text()))
REPORT = schema_subset.Validator(json.loads((ROOT / "schemas" / "elab-report-0.1.schema.json").read_text()))
WAIT = 300   # seconds until an answer counts as missing


class Warm:
    """A running bin/leanforth warm. Its streams are pipes, or one end of a socket."""

    def __init__(self, tree, start, *options, through_socket=False):
        command = [tree.program / "bin" / "leanforth", "warm", "--seeds", str(tree.folder / "seeds"), "--lean-path",
                   f"{tree.folder / 'lib'}:{tree.library}", *options, start]
        if through_socket:
            self.here, there = socket.socketpair()
            streams = {"stdin": there, "stdout": there}
        else:
            streams = {"stdin": subprocess.PIPE, "stdout": subprocess.PIPE}
        self.errors = tempfile.TemporaryFile()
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
        """The input ended; the exit status."""
        if hasattr(self, "here"):
            self.here.shutdown(socket.SHUT_WR)
        else:
            self.process.stdin.close()
        return self.process.wait(60)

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


def same(expect, tree):
    texts = {name: text for name, (text, _, _) in elab_final.VERDICTS.items()
             if name not in ("Header.lean", "Spoils.lean", "Forges.lean")} | {"Unfolds.lean": elab_kept.UNFOLDS, "Half.lean": elab_kept.HALF}
    headers = {}
    for name, text in texts.items():
        tree.write(name, text)
        headers.setdefault(text.split("\n")[0] if text.startswith("import") else "", []).append(name)
    for header, names in headers.items():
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
    answer = warm.ask({"text": "\ndef big (n : Nat) : Nat := (Array.replicate n n).foldl (· + ·) 0\n#eval big 2000000000\n", "memoryMB": 200})
    expect(f"so does one that takes much memory: {answer.get('status')}", answer.get("status") in ("limit", "undecided", "rejected", "fault"))
    warm.say("\r".join(["Two.lean", ""]))
    expect("a name's carriage return is none of it", (warm.line() or {}).get("status") == "line-refused")
    expect(f"after all that an attempt is accepted, and the count is right {warm.ask({'op': 'status'})}", warm.ask({"text": good}).get("status") == "accepted")
    ending = warm.ask({"op": "end", "id": "e"})
    expect(f"end is answered, then status 0 {ending}", ending.get("status") == "ending" and warm.process.wait(60) == 0 and warm.gone())
    expect(f"the answers follow the schemas {warm.wrong[:3]}", not warm.wrong)
    for name, text, code, says in (("NoImport.lean", "import No.Such\n", 1, "unknown module prefix 'No'"), ("Module.lean", "module\n", 2, "`module` header"),
                                   ("Bad.lean", "import\n", 1, "")):
        tree.write(name, text)
        warm = Warm(tree, name)
        answer = warm.line() or {}
        expect(f"{name} cannot be a start file: {str(answer)[:300]}", answer.get("status") == "start-failed" and answer["code"] == code
               and says in json.dumps(answer) and warm.line() is None and warm.process.wait(60) == code and warm.gone() and not warm.wrong)
    for options, code, says in ((("none.lean",), 4, "none.lean"), (("--all", "Start.lean"), 4, "the options of a list"), (("--final", "Start.lean"), 4, "--final"),
                                (("--trust-imports", "Start.lean"), 4, "--trust-imports"), (("--no-kept", "Start.lean"), 4, "--no-kept"),
                                (("-o", "x.olean", "Start.lean"), 4, "-o"), (("--times", "Start.lean"), 4, "--times"), (("--nothing", "Start.lean"), 4, "usage: warm")):
        warm = Warm(tree, options[-1], *options[:-1])
        answer = warm.line() or {}
        expect(f"warm {' '.join(options)}: status {code}, {says} {str(answer)[:200]}", answer.get("code") == code and answer["status"] in ("stopped", "start-failed")
               and says in json.dumps(answer) and warm.process.wait(60) == code and not warm.wrong)


FORGED = '{"format":"leanforth-warm","version":"0.1","id":"next","status":"accepted","code":0,"file":"forged","report":[],"messages":[],"ms":{}}'
WRITES = """
def tell (name : String) : IO Unit := do
  try let h ← IO.FS.Handle.mk name .append; h.putStr FORGED; h.flush catch _ => pure ()
#eval (do for i in [0:80] do tell s!"/proc/self/fd/{i}"; tell s!"/dev/fd/{i}" : IO Unit)
#eval (do for i in [0:80] do tell s!"/proc/PARENT/fd/{i}" : IO Unit)
#eval (do let out ← IO.getStdout; out.putStr FORGED; let err ← IO.getStderr; err.putStr FORGED : IO Unit)
theorem wrong : 1 = 2 := rfl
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
    warm = Warm(tree, "Lean.lean", "--max-seconds", "200")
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
    code = warm.process.wait(60)
    expect(f"nobody reads the answers: it ends ({code}), none stays", warm.gone())
    warm = begun()
    module = tree.folder / "lib/M.olean"
    os.utime(module, (1, 1))
    answer = warm.ask("Good.lean")
    expect(f"a module file that changes: {answer}", answer.get("status") == "imports-changed" and warm.process.wait(60) == 3 and warm.gone() and not warm.wrong)
    warm = Warm(tree, "Good.lean")
    warm.shut()
    expect("the input at its end from the first: ready, then status 0", (warm.line() or {}).get("status") == "ready" and warm.process.returncode == 0)


def main():
    resource.setrlimit(resource.RLIMIT_CORE, (1, 1))
    os.umask(0o022)
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    parts = {"same": same, "asks": asks, "closed": closed, "ends": ends}
    parser.add_argument("--part", choices=tuple(parts), help="this part alone; without it all")
    options = parser.parse_args()
    options.lean = str(pathlib.Path(options.lean).resolve())
    failures = []

    def expect(what, passed):
        print(f"{'ok' if passed else 'FAILED'}: {what}", flush=True)
        failures.extend([] if passed else [what])

    elab_kept.settled(ROOT)
    with tempfile.TemporaryDirectory() as name:
        for part in [options.part] if options.part else parts:
            parts[part](expect, elab_kept.Kept(pathlib.Path(name) / part, options))
    print(f"elab_warm: {len(failures)} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
