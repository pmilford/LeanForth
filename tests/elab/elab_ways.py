#!/usr/bin/env python3
"""Every way of `elab` says the same of a file that uses imported unsafe definitions and types (make test-elab-ways).

  python3 tests/elab/elab_ways.py --seeds DIR --lean LEAN --gforth GFORTH

The modules and the files below are compiled by pinned Lean: the library's process of a list plans by the files' own
modules. Then each file is run alone, in a list with one and with two processes at once, in a list with --separate, twice with
kept proofs, in a final run and by `warm`. Of each way the status and each declaration's verdict must be those written here (NOT_YET: what a way does not take).
`Forged`, which no Lean makes, has a safe definition over each group of unsafe ones: what uses it is refused in every way.
"""
import argparse, json, os, pathlib, subprocess, sys, tempfile

from elab_corpus import ROOT, toolchain

GROUPS = """{} unsafe def ping (n : Nat) : Nat := pong n
{} unsafe def pong (n : Nat) : Nat := ping n
"""
MODULES = {
    "Loose": "mutual\n" + GROUPS.format("", "") + """end
unsafe def turn (n : Nat) : Nat := turn (n + 1)
unsafe def plain (n : Nat) : Nat := n
unsafe inductive Bad where
  | mk : (Bad → Nat) → Bad
mutual
unsafe inductive BadA where
  | mk : (BadB → Nat) → BadA
unsafe inductive BadB where
  | mk : (BadA → Nat) → BadB
end
""",
    "Shown": "module\nmutual\n" + GROUPS.format("@[expose] public", "@[expose] public") + "end\n",
}
FORGE = """import Lean
open Lean
def main : IO Unit := do
  let safe (n used : Name) : ConstantInfo := .defnInfo {
    name := n, levelParams := [], type := mkConst ``Nat
    value := mkApp (mkConst used) (mkRawNatLit 3), hints := .abbrev, safety := .safe }
  let all := #[safe `viaPing `ping, safe `viaTurn `turn]
  saveModuleData "Forged.olean" `Forged {
    isModule := false, imports := #[{ module := `Init }, { module := `Loose }]
    constNames := all.map (·.name), constants := all, extraConstNames := #[], entries := #[] }
"""
#        a file: its text, the status, and its verdicts
FILES = {
    "Mutual": ("import Loose\nunsafe def a : Nat := ping 3\n", 0, {"a": "relaxed"}),
    "Recursive": ("import Loose\nunsafe def a : Nat := turn 3\n", 0, {"a": "relaxed"}),
    "Plain": ("import Loose\nunsafe def a : Nat := plain 3\n", 0, {"a": "relaxed"}),
    "Type": ("import Loose\nunsafe def a : Bad := .mk fun _ => 1\n", 0, {"a": "relaxed"}),
    "Types": ("import Loose\nunsafe def a : BadA := .mk fun _ => 1\n", 0, {"a": "relaxed"}),
    "Header": ("module\npublic import Shown\nunsafe def a : Nat := ping 3\n", 0, {"a": "relaxed"}),
    "Safe": ("import Loose\ntheorem t : 1 + 1 = 2 := rfl\n", 0, {"t": "accepted"}),
    "ForgedGroup": ("import Forged\ntheorem t : viaPing = viaPing := rfl\n", 4, {"t": "not checked"}),
    "ForgedOne": ("import Forged\ntheorem t : viaTurn = viaTurn := rfl\n", 4, {"t": "not checked"}),
}
#        `warm` takes no file with a `module` header yet: status 2, nothing told
NOT_YET = {("warm", "Header"): (2, {})}


def told(lines):
    """{declaration: verdict} of a report's lines."""
    return {line["declaration"]: line["verdict"] for line in lines if "declaration" in line}


def json_lines(text):
    return [json.loads(line) for line in text.splitlines() if line.startswith("{")]


def main():
    ask = argparse.ArgumentParser()
    for name in ("--seeds", "--lean", "--gforth"):
        ask.add_argument(name, required=True)
    args = ask.parse_args()
    failures = 0
    with tempfile.TemporaryDirectory() as folder:
        folder = pathlib.Path(folder)
        env = dict(os.environ, GFORTH=args.gforth, LEANFORTH_SEEDS=str(pathlib.Path(args.seeds).resolve()),
                   LEANFORTH_KEPT=str(folder / "proofs.kept"), LEAN_PATH=f"{toolchain(args.lean) / 'lib' / 'lean'}:{folder}")

        def lean(*more):
            subprocess.run([args.lean, "-j", "2", *more], cwd=folder, env=env, check=True, timeout=300)

        def compiled(name, text):
            (folder / f"{name}.lean").write_text(text)
            lean("-o", f"{name}.olean", f"{name}.lean")

        def leanforth(*more, **how):
            return subprocess.run([ROOT / "bin" / "leanforth", *more], cwd=folder, env=env, text=True, timeout=900,
                                  capture_output=True, **how)

        def listed(*more):
            lines = json_lines(leanforth("elab", *more, "--all", "list", "--json").stdout)
            return {line["file"].removesuffix(".lean"): (line["status"], told(line["report"])) for line in lines
                    if line["format"] == "leanforth-elab-file"}

        def alone(name):
            run = leanforth("elab", "--no-kept", "--json", f"{name}.lean")
            return run.returncode, told(json_lines(run.stdout))

        def warm(name):
            answer = json_lines(leanforth("warm", f"{name}.lean", input=f"{name}.lean\n").stdout)[-1]
            return answer.get("code"), told(answer.get("report", []))

        for name, text in MODULES.items():
            compiled(name, text)
        (folder / "Forge.lean").write_text(FORGE)
        lean("--run", "Forge.lean")
        for name, (text, *_) in FILES.items():
            compiled(name, text)
        (folder / "list").write_text("".join(f"{name}.lean\n" for name in FILES))
        ways = {"alone": {name: alone(name) for name in FILES}, "in a list": listed("--no-kept", "--jobs", "1"),
                "in a list, two at once": listed("--no-kept", "--jobs", "2"),
                "in a list, --separate": listed("--no-kept", "--separate", "--jobs", "2"),
                "with kept proofs": listed("--kept"), "with kept proofs, again": listed("--kept"),
                "in a final run": listed("--final", "--jobs", "2"), "warm": {name: warm(name) for name in FILES}}
    for way, answers in ways.items():
        for name, (_, *wanted) in FILES.items():
            got, right = answers.get(name), NOT_YET.get((way, name), tuple(wanted))
            if got != right:
                failures += 1
                print(f"{way}: {name}: {got}, not {right}")
    print(f"elab ways: {len(FILES)} files in {len(ways)} ways, {failures} failures")
    return failures != 0


if __name__ == "__main__":
    sys.exit(main())
