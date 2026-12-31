#!/usr/bin/env python3
"""check_believing.py finds each way in which another file could set the question of region.fs."""
import pathlib, shutil, tempfile

from check_believing import faults

SOURCE = pathlib.Path(__file__).resolve().parents[2] / "src"
WAYS = ["['] ask ['] told ['] anew known-good!", "` known-good!".replace("` ", "`"), "lf-rt:known-good!", "KNOWN-GOOD!",
        "addr map-believed!", "true sums parts-on", "true modules-begun", "x kn kn-ask !", "true m mapped-believed !",
        "true regions-map", "false regions-map", "true maps maps-wanted !"]

with tempfile.TemporaryDirectory() as name:
    copy = pathlib.Path(name) / "src"
    shutil.copytree(SOURCE, copy)
    assert faults(copy) == []
    file = copy / "cli" / "final-run.fs"
    was = file.read_text()
    for way in WAYS:
        file.write_text(was + f"\n: set-it ( -- ) {way} ;\n")
        assert len(faults(copy)) == 1, way
    file.write_text(was + "\n\\ known-good! is in a comment\n")
    assert faults(copy) == []
    file.write_text(was)
    whole = copy / "cli" / "elab-all.fs"
    whole.write_text(whole.read_text().replace("may-believe? modules-begun", "true modules-begun"))
    assert len(faults(copy)) == 1
    for path in ("cli/elab.fs", "cli/warm.fs"):   # switched on, for good or by what a user gives
        for flag in ("true", "keeps?", "s\" LEANFORTH_MAP\" getenv nip 0<>", "[']"):
            shutil.copy(SOURCE / path, copy / path)
            shutil.copy(SOURCE / "cli/elab-all.fs", whole)
            assert faults(copy) == []
            (copy / path).write_text((SOURCE / path).read_text().replace("false regions-map", f"{flag} regions-map"))
            assert len(faults(copy)) == 1, (path, flag)
        shutil.copy(SOURCE / path, copy / path)
print("tests/core/check_believing.py: all tests passed")
