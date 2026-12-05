#!/usr/bin/env bash
# Init's export and its elaboration data for the daily runs on Init (make reference-simp-init
# and make reference-eqn-moves): DIR/init.ndjson (with its manifest) and DIR/init.elab.ndjson.
# FORMAT 4.1: Init exported by the pinned leanexport, its format-4.1 data; FORMAT 4.2: Init
# with its equation layer (scripts/export-eqns.sh: Init's, then the realized equations,
# matcher templates and the library's _simp_N helpers), its format-4.2 data
# (docs/programming/ELABORATION_DATA.md, "The Init equation layer"). Each export is checked by
# its SHA-256. INIT_EXPORT, when set, is an export of that SHA-256 to use instead of a new one
# (linked; its manifest is written in DIR, never beside it). Needs pinned Lean 4.35.0 (LEAN,
# never a proxy: scripts/lean_pin.py) and Python 3.
# Usage: LEAN=... bash tests/front/init-data.sh FORMAT DIR
set -eu
format=$1 work=$2
here=$(cd "$(dirname "$0")/../.." && pwd)
lean=$(python3 "$here/scripts/lean_pin.py" pinned)   # $LEAN or the pinned Lean, never a proxy
toolchain=$("$lean" --print-prefix)
leanexport=${LEANEXPORT:-$toolchain/bin/leanexport}
case $format in
  4.1) pin=c1b2071a6d2132ace8c4711499f078aab2117d925213d5a222a1fe843a59a179 ;;
  4.2) pin=46177ccbf40eccf5f2a13be8fc81976a68a5884812fd59962fa93486b8b81737 ;;
  *) printf 'init-data.sh: unknown format %s (4.1 or 4.2)\n' "$format" >&2; exit 2 ;;
esac
if [ -n "${INIT_EXPORT:-}" ]; then
  ln -s "$(cd "$(dirname "$INIT_EXPORT")" && pwd)/$(basename "$INIT_EXPORT")" "$work/init.ndjson"
elif [ "$format" = 4.2 ]; then
  LEAN="$lean" bash "$here/scripts/export-eqns.sh" "$work/init.ndjson" Init >/dev/null
else
  PATH="$toolchain/bin:$PATH" "$leanexport" Init >"$work/init.ndjson"
fi
digest=$(sha256sum "$work/init.ndjson" | cut -c1-64)
if [ "$digest" != "$pin" ]; then
  printf 'Unexpected Init export: %s\n' "$digest" >&2
  exit 1
fi
python3 "$here/scripts/export_manifest.py" "$work/init.ndjson"
ELAB_FORMAT=$format LEAN="$lean" bash "$here/scripts/export-elab.sh" "$work/init.elab.ndjson" \
  "$work/init.ndjson" Init >/dev/null
