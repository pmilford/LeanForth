#!/bin/bash
# Gforth-fast for one unit test file, with the words of src/ that the test loads translated
# to machine code (docs/design/MACHINE_CODE.md) after the line that native_line.py gives: what
# follows it runs on the machine code. make test-hosts names this script as its host "machine
# code". The arguments are Gforth's: options, the test file, the test's own.
# $LF_NATIVE_GFORTH is the gforth-fast. The data stack is as large as the locals stack that some
# tests ask for: Lean's functions keep their variables there as machine code. When no word got machine code the test has said
# nothing about it: that is a failure (exit 3), however the test itself ended. A file for
# which it must be so has a row in tests/ratchets/hosts-excluded.ratchet.
fast=${LF_NATIVE_GFORTH:?names gforth-fast}
here=$(realpath --relative-to=. "$(dirname "$0")/../..")   # as Gforth names a file, to load it once
none() { echo "gforth-native.sh: no machine code was made: $1" >&2; exit 3; }
before=()
while [ $# -gt 0 ]; do
  case $1 in *.fs) break ;; esac
  before+=("$1"); shift
done
[ $# -gt 0 ] || none "no test file is named"
place=$(python3 "$here/tests/support/native_line.py" "$1") || none "the lines of $1 were not read"
read -r line file <<< "$place"
[ "$line" -gt 0 ] || none "$1 loads no file of src/ before a context-new"
maker=$(realpath --relative-to="$(dirname "$file")" "$here/src/lib/native/translate.fs")
made=$(mktemp) || none "no temporary file"
trap 'rm -f "$made"' EXIT
LF_NATIVE_MADE=$made "$fast" -d 1M "${before[@]}" -m 256M "$here/tests/support/all-native.fs" \
  -e "s\" $file\" s\" $maker\" $line native-at" "$@"
status=$?
[ -s "$made" ] || none "$1 ended (exit $status) without it"
exit $status
