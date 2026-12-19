\ Unit tests of src/lib/fields.fs, the space-separated fields with %XX
\ escapes of the seed file (docs/development/SEED.md), outside the checker,
\ in the classes of docs/development/TEST_COVERAGE_REVIEW.md: the header's
\ example, each public word's results and stack effects, every outcome of
\ field-decode (ok, invalid for an empty field, a % without two hex
\ digits, a bad hex digit, a % alone inside a longer field), escapes of
\ every kind of byte, and field-number on digits, other bytes, an empty
\ field and a value past a cell. Loaded under HEX: the library must not
\ depend on BASE and must restore it.
include ../support/tester.fs
include ../support/checks.fs
hex require ../../src/lib/fields.fs base @ decimal constant base-after-load
T{ base-after-load -> 16 }T

\ ---- the interface: the public words are found, the helpers are not
T{ [defined] field-next [defined] field-decode [defined] field-number -> true true true }T
T{ [defined] hex-value [defined] decode-all -> false false }T

\ ---- field-next
T{ s" ab cd" field-next s" ab" compare >r s" cd" compare r> -> 0 0 }T
T{ s" ab" field-next s" ab" compare >r nip r> -> 0 0 }T
T{ s" " field-next nip >r nip r> -> 0 0 }T
\ two spaces give an empty field between them
T{ s" a  b" field-next 2drop field-next nip >r s" b" compare r> -> 0 0 }T
T{ s" a " field-next s" a" compare >r nip r> -> 0 0 }T

\ ---- field-decode: every outcome
create buf 64 allot
: decoded ( c-addr u -- c-addr' u' outcome ) tuck buf swap move buf swap field-decode ;
T{ s" c%20d%25" decoded >r s" c d%" compare r> -> 0 outcome-ok }T
T{ s" %" decoded >r nip r> -> 0 outcome-ok }T
T{ s" plain" decoded >r s" plain" compare r> -> 0 outcome-ok }T
T{ s" %41%62%7f" decoded >r s\" Ab\x7f" compare r> -> 0 outcome-ok }T
T{ s" %0a%00" decoded >r s\" \n\x00" compare r> -> 0 outcome-ok }T
T{ s" %4A%4a" decoded >r s" JJ" compare r> -> 0 outcome-ok }T
T{ buf 0 field-decode nip nip -> outcome-invalid }T
T{ s" a%4" decoded nip nip -> outcome-invalid }T
T{ s" a%" decoded nip nip -> outcome-invalid }T
T{ s" %g1" decoded nip nip -> outcome-invalid }T
T{ s" %1g" decoded nip nip -> outcome-invalid }T
T{ s" a%%" decoded nip nip -> outcome-invalid }T

\ ---- field-number
T{ s" 0" field-number -> 0 true }T
T{ s" 1234" field-number -> 1234 true }T
T{ s" 0007" field-number -> 7 true }T
T{ s" 9223372036854775807" field-number -> max-n true }T
T{ s" 9223372036854775808" field-number -> false }T
T{ s" 18446744073709551616" field-number -> false }T
T{ s" " field-number -> false }T
T{ s" 12a" field-number -> false }T
T{ s" -1" field-number -> false }T
T{ s" %" field-number -> false }T

\ ---- the header's example, its parts: ab, then c d% decoded, then nothing left
T{ s" ab c%20d%25" field-next s" ab" compare >r field-next field-decode >r s" c d%" compare
   rot drop r> r> -> 0 0 outcome-ok 0 }T
bye
