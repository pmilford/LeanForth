#!/usr/bin/env python3
"""Where the pinned Gforth is, for the scripts and tests that choose one themselves.

A folder of tools (a checkout's .tools) holds Gforth 1.0.2 in gforth-1.0.2, where README.md puts
it. A folder gforth beside or instead of it is from before 2026-12-29 (Gforth 1.0.0): it is used
when the first is not there, and gives the same answers. The same rule for shell scripts is
lf_local_gforth in scripts/start-limit.sh, and find_gforth in the Makefile;
tests/scripts/test_gforth_pin.py compares the three.

  local(tools, engine="gforth")  the engine's path in that folder of tools, a Path, or None
"""
from pathlib import Path

FOLDERS = ("gforth-1.0.2", "gforth")


def local(tools, engine="gforth"):
    found = (Path(tools) / folder / "bin" / engine for folder in FOLDERS)
    return next((path for path in found if path.is_file()), None)
