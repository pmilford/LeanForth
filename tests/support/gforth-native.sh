#!/bin/bash
# Gforth-fast for one unit test file, with the words of src/ that the test loads translated
# to machine code (docs/design/MACHINE_CODE.md) after the last of its own lines that require a
# file of src/ (and that stand before a context-new, after which none is made): what follows then runs on the machine code. make test-hosts names it as its
# host "machine code". The arguments are Gforth's: options, the test file, the test's own.
# $LF_NATIVE_GFORTH is the gforth-fast. A test without such a line, or of the generator
# itself, runs as it is.
fast=${LF_NATIVE_GFORTH:?names gforth-fast}
here=$(realpath --relative-to=. "$(dirname "$0")/../..")   # as Gforth names a file, to load it once
before=()
while [ $# -gt 0 ]; do
  case $1 in *.fs) break ;; esac
  before+=("$1"); shift
done
last=$([ $# -eq 0 ] || awk '/context-new/ {exit} /^require [^ ]*src\// {n = NR} END {if (n) print n}' "$1")
if [ -z "$last" ] || grep -qE '^require [^ ]*src/(lib/native/|load/elab-native)' "$1"; then
  exec "$fast" "${before[@]}" "$@"
fi
maker=$(realpath --relative-to="$(dirname "$1")" "$here/src/lib/native/translate.fs")
exec "$fast" "${before[@]}" -m 256M "$here/tests/support/all-native.fs" \
  -e "s\" $1\" s\" $maker\" $last native-at" "$@"
