#!/usr/bin/env bash
# LeanForth's syntax-data export (converter slice 1a;
# docs/programming/SYNTAX_DATA.md): for the modules of a Lean export, run
# scripts/export_syntax.lean with the pinned toolchain and write the file
# `leanforth parse --syntax` reads: Lean's token table, parser categories,
# the leading and trailing parsers of each category and every parser's
# combinator tree, Lean's built-in parsers included, under a header that
# binds them to the export's SHA-256. A development tool, run when a library
# is exported, like scripts/export.sh; a user who only parses needs no Lean.
#
# Usage: scripts/export-syntax.sh OUTPUT EXPORT MODULE...
#   EXPORT is the library export made by scripts/export.sh for the same
#   modules (its SHA-256 goes into OUTPUT's header), or - for none (the
#   tests' data: export_sha256 is then null). Writes OUTPUT only when every
#   step succeeds (OUTPUT.partial first).
# Environment:
#   LEAN  the pinned Lean 4.35.0 binary, never an elan proxy (default: the
#         project's .tools toolchain)
set -eu

here=$(cd "$(dirname "$0")/.." && pwd)
lean=${LEAN:-$here/.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
if [ $# -lt 3 ]; then
  sed -n '11,18p' "$0" >&2
  exit 2
fi
output=$1
export_file=$2
shift 2
[ "$export_file" = - ] || [ -f "$export_file" ] || { printf 'No export file: %s\n' "$export_file" >&2; exit 2; }

# Never run an elan proxy, nor anything not known to be a toolchain's Lean.
python3 "$here/scripts/lean_pin.py" check "$lean" || exit 1
version=$("$lean" --version)
case "$version" in
  'Lean (version 4.35.0,'*) ;;
  *) printf 'Expected Lean 4.35.0; got: %s\n' "$version" >&2; exit 1 ;;
esac
revision=$("$lean" --githash)
if [ "$revision" != eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]; then
  printf 'Unexpected Lean revision: %s\n' "$revision" >&2
  exit 1
fi
toolchain=$("$lean" --print-prefix)

raw=$(mktemp)
trap 'rm -f "$raw"' EXIT   # only this script's own temporary file
PATH="$toolchain/bin:$PATH" "$lean" -DwarningAsError=true --run "$here/scripts/export_syntax.lean" "$@" >"$raw"

# The header: format, Lean, the export's SHA-256, the modules, the number of
# records of each kind and the SHA-256 of every record line with its line feed.
python3 - "$raw" "$export_file" "$output.partial" "$revision" "$@" <<'PY'
import hashlib, json, sys
raw, export, out, githash = sys.argv[1:5]
modules = sys.argv[5:]
lines = open(raw, 'rb').read().splitlines(keepends=True)
kinds = ['category', 'leading', 'parser', 'token', 'trailing']
counts = dict.fromkeys(kinds, 0)
for line in lines:
    (kind,) = json.loads(line)
    counts[kind] += 1
head = {'syntax_data': {
    'export_sha256': None if export == '-' else hashlib.sha256(open(export, 'rb').read()).hexdigest(),
    'format': 'leanforth-syntax-data', 'format_version': '2',
    'lean_githash': githash, 'lean_version': '4.35.0', 'modules': modules,
    'records': counts, 'records_sha256': hashlib.sha256(b''.join(lines)).hexdigest()}}
with open(out, 'wb') as f:
    f.write(json.dumps(head, sort_keys=True, separators=(',', ':')).encode() + b'\n')
    f.writelines(lines)
PY
mv "$output.partial" "$output"
