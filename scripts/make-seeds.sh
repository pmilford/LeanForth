#!/usr/bin/env bash
# Makes the seeds of pinned Lean and the index beside them (docs/development/SEED.md,
# docs/adr/0036-seed-index.md):
#   scripts/make-seeds.sh DIR           init.seed, std.seed, lean.seed and seeds.index in DIR
#                                       (about 2 minutes, up to 4 GB; needs Lean)
#   scripts/make-seeds.sh --index DIR   seeds.index alone, for the seeds that are in DIR,
#                                       which are only read (a few seconds; needs no Lean)
# GFORTH and LEAN name the programs (default: those of .tools). A seed that is there is
# never written over; an index is replaced, whole or not at all.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd -P)
fail() { printf 'make-seeds: %s\n' "$1" >&2; exit "${2:-1}"; }
only=
if [ "${1:-}" = --index ]; then only=1; shift; fi
[ $# = 1 ] || fail "usage: scripts/make-seeds.sh [--index] DIR" 2
[ -d "$1" ] || fail "no such folder: $1" 2
dir=$(cd "$1" && pwd -P)
. "$root/scripts/start-limit.sh"
lf_local_gforth "$root/.tools" gforth || true
gforth=${GFORTH:-$lf_gforth}
lean=${LEAN:-$root/.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
export GFORTH_ENV=off
ulimit -u 1200
if [ -z "$only" ]; then
  for r in Init Std Lean; do
    seed=$dir/${r,,}.seed
    [ ! -e "$seed" ] || fail "$seed is there already; --index makes the index alone"
  done
  for r in Init Std Lean; do
    seed=$dir/${r,,}.seed
    "$lean" -DwarningAsError=true --run "$root/scripts/dump_ir.lean" "$seed" "$r"
    chmod a-w "$seed"
  done
fi
exec "$gforth" -m 64M "$root/src/il/index-make.fs" -e "next-arg index-command (bye)" "$dir" </dev/null
