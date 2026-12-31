#!/usr/bin/env python3
"""bin/leanforth elab, convert, warm and build with seeds that LeanForth does not know (docs/adr/0040-pinned-seeds.md; make test-elab-seeds SEED=DIR).

  python3 tests/elab/elab_seeds.py --seeds DIR --lean LEAN --gforth GFORTH

The seeds of DIR are linked into folders of the test's own, never written; what is changed is a copy. The known seeds: nothing is
said of them, JSON has "seeds":"known", with a file more in the folder as without. One bit changed in each of the three, two of them
exchanged: the run goes on, says OTHER SEEDS first and never a bare `accepted`; --own-seeds says OWN SEEDS; --final refuses them,
names the seed and accepts nothing. A seed that is missing or cut short: status 4. The attack that this is for, one word of
init.seed changed (str Ne to str Eq) so that `(1 : Nat) ≠ 1` is given to the kernel as `1 = 1`, in each way a file can be run.
"""
import argparse, json, pathlib, subprocess, sys, tempfile

from elab_corpus import ROOT
from elab_index import SEEDS, Runs, changed, linked

ATTACK_LINE, ATTACK = 50163, (b"V 1 obj str Ne\n", b"V 1 obj str Eq\n")
FALSE = "theorem t : (1 : Nat) ≠ 1 := rfl\n"
OTHER, OWN = "OTHER SEEDS: ", "OWN SEEDS (--own-seeds): "


def bit_changed(path, seeds):
    """The unit's name in the first line, which nothing reads: the seed loads and does what it did."""
    head, _, rest = (seeds / path.name).read_bytes().partition(b"\n")
    changed(path, head[:-1] + bytes([head[-1] ^ 1]) + b"\n" + rest)


def attacked(path, seeds):
    lines = (seeds / path.name).read_bytes().split(b"\n")
    assert lines[ATTACK_LINE - 1] + b"\n" == ATTACK[0], "the attack's line is another one: these are other seeds"
    lines[ATTACK_LINE - 1] = ATTACK[1][:-1]
    changed(path, b"\n".join(lines))


def told(run):
    """The report's lines, from its first on."""
    lines = run[1]
    return lines[lines.index("---- LeanForth's report ----") + 1:] if "---- LeanForth's report ----" in lines else lines


def last(run):
    """The summary of a run's JSON, a list's or a file's: the last line but that of --kept."""
    return json.loads([line for line in run[1] if line.startswith("{") and '"leanforth-elab-kept"' not in line][-1])


def bare(run):
    """Whether a line says accepted, or proved, and not with which seeds. (Not the reason why a run was refused.)"""
    return any(word in line for line in run[1] if not line.startswith("not accepted: ")
               for word in (": accepted;", "accepted:", '"verdict":"accepted"', '"proved":true', '"accepted":1'))


def known(runs, own, good):
    whole = runs.elab(own, "--no-kept", file="good.lean")
    runs.want("the known seeds, whole: accepted, nothing said of them",
              whole[0] == 0 and bare(whole) and not any("SEEDS" in line for line in whole[1]))
    runs.want("the index is made", runs.make(own) == 0)
    runs.want("by the index the same", runs.elab(own, "--no-kept", file="good.lean")[:2] == whole[:2])
    runs.want("as JSON: known", last(runs.elab(own, "--no-kept", "--json", file="good.lean"))["seeds"] == "known")
    (own / "more.seed").write_text("lfseed 2 of another Lean\n")
    runs.want("a file more in the folder changes nothing", runs.elab(own, "--no-kept", file="good.lean")[:2] == whole[:2])
    final = runs.elab(own, "--final", file="good.lean")
    runs.want("--final takes them, with a file more too", final[0] == 0 and bare(final) and not any("SEEDS" in line for line in final[1]))
    return told(whole)


def other(runs, what, folder, right):
    """The run goes on and has the known seeds' report, but for what it says of the seeds."""
    run = runs.elab(folder, "--no-kept", file="good.lean")
    lines = told(run)
    runs.want(f"{what}: goes on, status 6, and says so first", run[0] == 6 and lines[0].startswith(OTHER) and not bare(run))
    runs.want(f"{what}: else the same report", [line.replace(" with other seeds", "") for line in lines[1:]] == right)


def refused(runs, what, folder, seed, *more):
    run = runs.elab(folder, "--final", *more, file="good.lean")
    runs.want(f"{what}: --final refuses it by its name",
              run[0] == 4 and any(f"{seed} is another file" in line for line in run[1]) and not bare(run))
    runs.want(f"{what}: and says other in JSON", last(runs.elab(folder, "--final", "--json", *more, file="good.lean"))["seeds"] == "other")


def each_seed(runs, folder, seeds, right):
    for name in SEEDS:
        there = linked(folder / f"bit-{name}", seeds)
        bit_changed(there / name, seeds)
        other(runs, f"one bit of {name}", there, right)
        refused(runs, f"one bit of {name}", there, name)
        (there / name).unlink()
    refused(runs, "as Forth", folder / "attack", "init.seed", "--no-machine-code")


def gone_or_short(runs, folder, seeds):
    for name in SEEDS:
        there = linked(folder / f"gone-{name}", seeds)
        (there / name).unlink()
        for way in ("--no-kept", "--final"):
            run = runs.elab(there, way, "--json", file="good.lean")
            runs.want(f"no {name}, {way}: status 4", run[0] == 4 and last(run)["accepted"] == 0 and last(run)["seeds"] == "not read")
    there = linked(folder / "short", seeds)
    changed(there / "std.seed", (seeds / "std.seed").read_bytes()[:-1])
    run = runs.elab(there, "--no-kept", "--json", file="good.lean")
    runs.want("std.seed without its last byte: status 4", run[0] == 4 and last(run)["accepted"] == 0 and last(run)["seeds"] == "other")
    refused(runs, "std.seed without its last byte", there, "std.seed")
    there = linked(folder / "exchanged", seeds)
    for name, of in (("init.seed", "std.seed"), ("std.seed", "init.seed")):
        (there / name).unlink()
        (there / name).symlink_to(seeds / of)
    run = runs.elab(there, "--no-kept", "--json", file="good.lean")
    runs.want("two seeds exchanged: other, or no verdict", last(run)["seeds"] == "other" and not bare(run))
    refused(runs, "two seeds exchanged", there, "init.seed")


def own_seeds(runs, folder):
    """The option in place of --seeds, which the last one of several overrules."""
    there = folder / "attack"
    own = lambda *more, file="false.lean": runs.elab(there, "--own-seeds", there, *more, file=file)
    run = own("--no-kept")
    runs.want("--own-seeds: said in its own words", run[0] == 0 and told(run)[0].startswith(OWN) and "t: accepted with own seeds;" in "".join(run[1])
              and not bare(run))
    run = own("--no-kept", "--json")
    runs.want("--own-seeds as JSON", last(run)["seeds"] == "own" and not bare(run))
    run = own("--final")
    runs.want("--own-seeds with --final: refused", run[0] == 4 and "--final is not given with --own-seeds" in "".join(run[1]))
    run = runs.elab(folder / "seeds", "--own-seeds", folder / "seeds", "--no-kept", "--json", file="good.lean")
    runs.want("--own-seeds and the known ones: known", run[0] == 0 and last(run)["seeds"] == "known")


def attack(runs, folder, own):
    """The false theorem in each way a file can be run: never a bare `accepted`."""
    right = runs.elab(own, "--no-kept", file="false.lean")
    runs.want("the known seeds refuse the false theorem", right[0] == 1 and not bare(right))
    there = folder / "attack"
    (folder / "list").write_text("false.lean\n")
    for way in (("--no-kept",), ("--no-kept", "--no-machine-code"), ("--kept",), ("--kept",), ("--kept", "--jobs", "2"), ("--trust-imports",)):
        run = runs.elab(there, *way, file="false.lean")
        runs.want(f"attack, {' '.join(way)}: said first, no bare accepted", told(run)[0].startswith(OTHER) and not bare(run))
    for way in (("--all",), ("--separate", "--all"), ("--kept", "--all")):
        for form in ((), ("--json",)):
            run = runs.elab(there, *form, *way, file="list")
            said = last(run)["seeds"] == "other" if form else any(line.startswith(OTHER) for line in run[1])
            runs.want(f"attack, {' '.join(form + way)}: said, no bare accepted", said and not bare(run))
    for way in (("--final",), ("--final", "--no-machine-code"), ("--final", "--jobs", "2"), ("--final", "--all")):
        run = runs.elab(there, *way, file="list" if "--all" in way else "false.lean")
        runs.want(f"attack, {' '.join(way)}: refused", run[0] == 4 and "init.seed is another file" in "".join(run[1]) and not bare(run))
    made = runs.make(there)
    run = runs.elab(there, "--no-kept", file="false.lean")
    runs.want("attack, an index made of these seeds: read whole, said", made == 0 and told(run)[0].startswith(OTHER) and not bare(run))
    (there / "seeds.index").write_bytes((own / "seeds.index").read_bytes())
    run = runs.elab(there, "--no-kept", file="false.lean")
    runs.want("attack, the known index beside them: read whole, said", told(run)[0].startswith(OTHER) and not bare(run) and len(run[2]) == 1)


def built_over(runs, folder, own, leanforth):
    """A folder that a build with own seeds made: a module of it is taken over with the same seeds, never with others."""
    for option, seeds, word, taken in (("--own-seeds", folder / "attack", "own", True), ("--seeds", own, "known", False),
                                       ("--seeds", own, "known", True), ("--own-seeds", folder / "attack", "own", False)):
        run = leanforth("build", own, option, seeds, "--source", folder / "sources", "-o", folder / "built-own", "--json", "Alone")
        lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
        runs.want(f"build over a folder made before, {word} seeds: {'taken over' if taken else 'elaborated again'}",
                  run.returncode == 0 and all(line["seeds"] == word for line in lines)
                  and [line["taken"] for line in lines if "module" in line] == [taken])


def commands(runs, folder, own):
    """convert, warm and build, which take the same options."""
    def leanforth(command, seeds, *more, text=""):
        return subprocess.run([ROOT / "bin" / "leanforth", command, "--seeds", seeds, *more], cwd=folder, env=runs.environment, text=True,
                              input=text, timeout=900, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    for seeds, word in ((own, "known"), (folder / "attack", "other")):
        run = leanforth("convert", seeds, "--json", "-o", f"{word}.lf", "good.lean")
        runs.want(f"convert: {word}", f'"seeds":"{word}"' in run.stdout)
        run = leanforth("warm", seeds, "good.lean", text="false.lean\n")
        answers = [json.loads(line) for line in run.stdout.splitlines()]
        runs.want(f"warm: {word} in each answer", len(answers) >= 2 and all(answer["seeds"] == word for answer in answers))
        runs.want(f"warm, {word}: the false theorem is not accepted", answers[1]["status"] == {"known": "rejected", "other": "accepted-other-seeds"}[word])

    (folder / "sources").mkdir()
    (folder / "sources" / "Alone.lean").write_text("prelude\n")
    for option, seeds, status, word in (("--seeds", own, 0, "known"), ("--seeds", folder / "attack", 4, "other"),
                                        ("--own-seeds", folder / "attack", 0, "own")):
        run = leanforth("build", own, option, seeds, "--source", folder / "sources", "-o", folder / f"built-{word}", "--json", "Alone")
        lines = [json.loads(line) for line in run.stdout.splitlines() if line.startswith("{")]
        runs.want(f"build: {word} in each line, status {status}", run.returncode == status and all(line["seeds"] == word for line in lines))
        runs.want(f"build, {word}: the module file is there only with seeds that somebody vouches for",
                  (folder / f"built-{word}" / "Alone.olean").exists() == (status == 0))
        runs.want(f"build, {word}: counted by its own name", lines[-1].get({"known": "accepted", "other": "stopped", "own": "acceptedWithSeeds"}[word])
                  not in (None, 0) and lines[-1].get("accepted", 0) == (1 if word == "known" else 0))
    built_over(runs, folder, own, leanforth)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("--seeds", "--lean", "--gforth"):
        parser.add_argument(option, required=True)
    options = parser.parse_args()
    seeds = pathlib.Path(options.seeds).resolve()
    with tempfile.TemporaryDirectory() as name:
        folder = pathlib.Path(name)
        runs, own = Runs(options, folder), linked(folder / "seeds", seeds)
        (folder / "good.lean").write_text("theorem good (a b : Nat) : a + b = b + a := by omega\n")
        (folder / "false.lean").write_text(FALSE)
        attacked(linked(folder / "attack", seeds) / "init.seed", seeds)
        right = known(runs, own, "good.lean")
        each_seed(runs, folder, seeds, right)
        gone_or_short(runs, folder, seeds)
        attack(runs, folder, own)
        own_seeds(runs, folder)
        commands(runs, folder, own)
    print(f"elab seeds: {len(runs.bad)} failures")
    return 1 if runs.bad else 0


if __name__ == "__main__":
    sys.exit(main())
