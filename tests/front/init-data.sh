#!/usr/bin/env bash
# Init's export and its elaboration data for the daily runs on Init (make reference-simp-init
# and make reference-eqn-moves): DIR/init.ndjson (with its manifest) and DIR/init.elab.ndjson.
# FORMAT 4.1: Init exported by the pinned leanexport, its format-4.1 data; FORMAT 4.2: Init
# with its equation layer (scripts/export-eqns.sh: Init's, then the realized equations,
# matcher templates and the library's _simp_N helpers), its format-4.2 data
# (docs/programming/ELABORATION_DATA.md, "The Init equation layer"); FORMAT 4.3: the same
# export, its format-4.3 data (also the merged-binder list); FORMAT 4.4: the same export, its
# format-4.4 data (also the @[refl] lemmas and coe_decl tags, batch 12); FORMAT 4.5: the same export,
# its format-4.5 data (also protected names, aliases and binder names, converter batch 1e). Each
# export is checked by
# its SHA-256. INIT_EXPORT, when set, is an export of that SHA-256 to use instead of a new one
# (linked; its manifest is written in DIR, never beside it). INIT_DATA_ELAB, when set, is data of
# FORMAT for that export, written before by this script, to use instead of new data (copied and
# bound in DIR's manifest; its header must name FORMAT and the export). Needs pinned Lean 4.35.0 (LEAN,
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
  4.2|4.3|4.4|4.5) pin=cd2dc76ab5fb2b824b2306b06c882d3f0479b80477b8747de1b68ac2fde0e2e3 ;;
  *) printf 'init-data.sh: unknown format %s (4.1, 4.2, 4.3, 4.4 or 4.5)\n' "$format" >&2; exit 2 ;;
esac
if [ -n "${INIT_EXPORT:-}" ]; then
  ln -s "$(cd "$(dirname "$INIT_EXPORT")" && pwd)/$(basename "$INIT_EXPORT")" "$work/init.ndjson"
elif [ "$format" != 4.1 ]; then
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
if [ -n "${INIT_DATA_ELAB:-}" ]; then
  # Data written before by this script for FORMAT and this export (batch 12: one regeneration
  # serves every run): its header must say both; copied, and bound in DIR's manifest.
  python3 - "$INIT_DATA_ELAB" "$format" "$pin" "$work" "$here/scripts" <<'EOF'
import json, shutil, sys
data, form, pin, work, scripts = sys.argv[1:]
sys.path.insert(0, scripts)
import export_elab
with open(data, encoding="utf-8") as lines:
    head = json.loads(lines.readline())["elab_data"]
if head["format_version"] != form or head["export_sha256"] != pin:
    sys.exit(f"init-data.sh: {data} is not format-{form} data of export {pin[:8]}")
shutil.copyfile(data, f"{work}/init.elab.ndjson")
with open(f"{work}/init.elab.ndjson", encoding="utf-8") as copied:
    export_elab.bind(f"{work}/init.ndjson", copied.readline())
EOF
else
  ELAB_FORMAT=$format MERGED_LAYER=1 LEAN="$lean" bash "$here/scripts/export-elab.sh" "$work/init.elab.ndjson" \
    "$work/init.ndjson" Init >/dev/null
fi
