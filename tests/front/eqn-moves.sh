#!/usr/bin/env bash
# The equation data's counter moves against pinned Lean's on all of Init (make
# reference-eqn-moves, part of make daily only; review simp-family-2's second re-check L4):
# Init with its equation layer and its format-4.2 data, as make reference-simp-init's
# SIMP_INIT_EQNS=1 run builds them (tests/front/init-data.sh 4.2), then
# tests/front/check_eqn_moves.py, which runs pinned Lean's tests/front/eqn-moves.lean on every
# Init definition and every crossing pair the data names and fails on any unmarked difference
# from src/front/eqns.fs's rule (docs/programming/ELABORATION_DATA.md, "The moves"). About 4
# minutes. INIT_EXPORT, when set, is the equation layer's export (SHA-256 46177ccb...) to use
# instead of a new one. Needs pinned Lean 4.35.0 (LEAN) and Python 3.
# Usage: LEAN=... bash tests/front/eqn-moves.sh
set -eu
lean=$(python3 "$(dirname "$0")/../../scripts/lean_pin.py" pinned)   # $LEAN or the pinned Lean, never a proxy
work=$(mktemp -d)
names="init.ndjson init.ndjson.manifest.json init.elab.ndjson"
trap 'for n in $names; do rm -f "$work/$n"; done; rmdir "$work"' EXIT
LEAN="$lean" bash "$(dirname "$0")/init-data.sh" 4.2 "$work"
LEAN="$lean" python3 "$(dirname "$0")/check_eqn_moves.py" "$work/init.elab.ndjson" "$work/init.ndjson"
