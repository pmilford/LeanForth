#!/usr/bin/env bash
# LeanForth's equation layer (simp family, data piece D; the owner's decision
# of 2026-12-03, docs/project/OWNER_DECISIONS.md "simp family: equation data,
# format 4.2 and `by-unfold`"; docs/programming/ELABORATION_DATA.md, "Format
# 4.2: the equation data"): the export of MODULE... as scripts/export.sh
# writes it, byte for byte, followed by the equation theorems pinned Lean
# realizes on demand (f.eq_N, and f.eq_def of a recursive f), the matchers'
# equation templates and splitters (under the private prefix of module
# LeanForthEqns), the default simp set's _simp_N helpers and the instances
# under a private name (simp batch 8), which leanexport leaves out as
# internal names; then its manifest. With --layer-only, the
# added constants alone, each with its dependencies. scripts/export_simp.lean
# --export does the work; LeanForth's kernel checks the result like any
# export, for instance as a layer on the library's snapshot:
#   leanforth check --snapshot init.lfsn --save-snapshot eqns.lfsn OUTPUT
#
# Usage: scripts/export-eqns.sh OUTPUT [--layer-only] MODULE...
#   Writes OUTPUT and OUTPUT.manifest.json (OUTPUT.partial first, renamed
#   only when Lean succeeds); the counts and times go to standard error.
# Environment:
#   LEAN       the pinned Lean 4.35.0 binary, never an elan proxy (default:
#              the project's .tools toolchain)
#   LEAN_PATH  where Lean finds the modules' .olean files (Init needs none)
set -eu

here=$(cd "$(dirname "$0")/.." && pwd)
lean=${LEAN:-$here/.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
if [ $# -lt 2 ]; then
  sed -n '17,19p' "$0" >&2
  exit 2
fi
output=$1
shift
python3 "$here/scripts/lean_pin.py" check "$lean" || exit 1
revision=$("$lean" --githash)
if [ "$revision" != eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]; then
  printf 'Unexpected Lean revision: %s\n' "$revision" >&2
  exit 1
fi
toolchain=$("$lean" --print-prefix)
partial="$output.partial"
trap 'rm -f "$partial"' EXIT   # only this script's own partial file
PATH="$toolchain/bin:$PATH" "$lean" -DwarningAsError=true --run \
  "$here/scripts/export_simp.lean" --export "$@" >"$partial"
mv "$partial" "$output"
python3 "$here/scripts/export_manifest.py" "$output"
printf 'Wrote %s and %s.manifest.json\n' "$output" "$output"
