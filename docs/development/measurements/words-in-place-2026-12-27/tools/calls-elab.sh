#!/usr/bin/env bash
# calls-elab.sh TREE DIR FILE.lean [OPTION...]: elaborate and check FILE with every basic block of TREE's Forth counted
# (scripts/coverage-prelude.fs); the counts go to DIR/run.*. GFORTH names the gforth-fast to run, SEEDS the folder of
# the seeds, LEAN_PATH the folders of the module files.
set -eu
tree=$1 dir=$2 file=$3
shift 3
mkdir -p "$dir"
export LF_COVERAGE_GFORTH=$GFORTH LF_COVERAGE_DIR=$dir GFORTH_ENV=off
"$tree/scripts/coverage-gforth.sh" -m 3G -d 64M -r 128M -l 64M "$tree/src/load/elab.fs" -e "elab-run bye" \
  --seeds "$SEEDS" "$@" "$file" > "$dir/out"
