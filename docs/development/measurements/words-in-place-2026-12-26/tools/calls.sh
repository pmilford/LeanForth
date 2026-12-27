#!/usr/bin/env bash
# calls.sh TREE DIR EXPORT: check EXPORT at one job with every basic block of TREE's Forth counted
# (scripts/coverage-prelude.fs); the counts go to DIR/run.*. GFORTH names the gforth-fast to run.
set -eu
mkdir -p "$2"
export LF_COVERAGE_GFORTH=$GFORTH LF_COVERAGE_DIR=$2 GFORTH=$1/scripts/coverage-gforth.sh
"$1/bin/leanforth" check --no-manifest --json --jobs 1 --fuel 1000000000 "$3" > "$2/out.json"
