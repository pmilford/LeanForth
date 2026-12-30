#!/bin/bash
# gforth-fast for one run of a test, with LeanForth's words as machine code (docs/design/MACHINE_CODE.md):
# as GFORTH it turns a whole test run into one on the machine code (make test-machine-code; make test-hosts
# names it as its host "machine code"). The arguments are Gforth's: options, a Forth file, its own.
#   src/load/elab.fs       becomes elab-native.fs, what a user's elab runs
#   another file, a test or an entry of src/load/: the words of src/ that it loads are translated after
#                          the line that native_line.py gives; what follows it runs on the machine code
#   a file that reads LF_MACHINE_CODE makes the machine code itself, and fails when there is none
# When no word got machine code the run has said nothing about it: that is a failure (exit 3), however the
# test itself ended. As Forth, on gforth-fast: a file with a native row in tests/ratchets/hosts-excluded.ratchet,
# a run with --no-machine-code, one of another entry NAME-native.fs, which decides by itself, one without a file,
# one of a module of src/ that is only loaded, and one of a file that a test wrote outside every copy of LeanForth
# and that has no line which loads a file of src/.
# $LF_NATIVE_GFORTH is the gforth-fast (else that of .tools/ or the PATH). Each run adds a line to $LF_WAY_LOG,
# if set: its way and its file.
tree=$(cd "${BASH_SOURCE[0]%/*}/../.." && pwd -P)
. "$tree/scripts/start-limit.sh"
lf_local_gforth "$tree/.tools" gforth-fast || true
fast=${LF_NATIVE_GFORTH:-$lf_gforth}
[ -x "$fast" ] || fast=$(command -v gforth-fast) || { echo "gforth-native.sh: no gforth-fast (LF_NATIVE_GFORTH)" >&2; exit 3; }
none() { echo "gforth-native.sh: no machine code was made: $1" >&2; exit 3; }
way() { [ -z "${LF_WAY_LOG:-}" ] || echo "$1 ${file:-none}" >> "$LF_WAY_LOG"; }
before=() file=
for argument in "$@"; do
  case $argument in *.fs) file=$argument; break ;; esac
  before+=("$argument")
done
as_forth() { way "forth: $1,"; exec "$fast" "${given[@]}"; }
given=("$@")
[ -n "$file" ] || as_forth "no file"
root=$(realpath -s "$file"); [ -f "$root" ] || none "there is no $file"
# The generator is the one of the copy of LeanForth that the file lies in, and is named as the file is, to be loaded once.
while [ "$root" != / ] && [ ! -e "$root/src/lib/native/noted.fs" ]; do root=$(dirname "$root"); done
outside=
[ "$root" != / ] || { root=$tree outside=yes; }
name=$(realpath -s --relative-to="$root" "$file")
case $file in /*) here=$root support=$tree ;; *) here=$(realpath --relative-to=. "$root") support=$(realpath --relative-to=. "$tree") ;; esac
awk -v f="$name" '$1 == f && $2 == "native" { found = 1 } END { exit !found }' "$tree/tests/ratchets/hosts-excluded.ratchet" &&
  as_forth "listed"
case " $* " in *" --no-machine-code "*) as_forth "asked" ;; esac
shift $((${#before[@]} + 1))
case $file in
  *src/load/*-native.fs) as_forth "its own way" ;;
esac
case $name in
  src/main.fs | src/load/*) ;;
  src/*) as_forth "a module, loaded alone" ;;
esac
if grep -qs LF_MACHINE_CODE "$file"; then
  way "machine code: by itself,"; LF_MACHINE_CODE=1 exec "$fast" "${given[@]}"
fi
made=$(mktemp) || none "no temporary file"
trap 'rm -f "$made"' EXIT
export LF_NATIVE_MADE=$made
case $file in
  *src/load/elab.fs)
    "$fast" "${before[@]}" "${file%.fs}-native.fs" "$support/tests/support/code-made.fs" "$@"; status=$? ;;
  *)
    place=$(python3 "$tree/tests/support/native_line.py" "$file") || none "the lines of $file were not read"
    read -r line file_at <<< "$place"
    [ "$line" -gt 0 ] || [ -z "$outside" ] || as_forth "written by a test, loads src/ later or not at all"
    [ "$line" -gt 0 ] || none "$file loads no file of src/ before a context-new"
    maker=$(realpath -s --relative-to="$(dirname "$file_at")" "$root/src/lib/native/translate.fs")
    "$fast" -m 256M "${before[@]}" "$here/src/lib/native/noted.fs" "$support/tests/support/all-native.fs" \
      -e "s\" $file_at\" s\" $maker\" $line native-at" "$file" "$@"; status=$? ;;
esac
[ -s "$made" ] || none "$file ended (exit $status) without it"
way "machine code:"
exit $status
