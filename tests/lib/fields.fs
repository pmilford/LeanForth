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
T{ [defined] hex-value [defined] decode-all [defined] byte-at -> false false false }T

\ ---- field-next (the stack words are in definitions: >r is compile-only)
: field= ( c-addr u c-addr2 u2 -- rest-addr rest-u flag ) 2>r field-next 2r> compare 0= ;
T{ s" ab cd" s" ab" field= -rot s" cd" compare -> true 0 }T
T{ s" ab" s" ab" field= rot drop -> 0 true }T
T{ s" " field-next nip rot drop -> 0 0 }T
\ two spaces give an empty field between them
T{ s" a  b" field-next 2drop field-next nip -rot s" b" compare -> 0 0 }T
T{ s" a " s" a" field= rot drop -> 0 true }T

\ ---- field-decode: every outcome
create buf 64 allot
: decoded ( c-addr u -- c-addr' u' outcome ) tuck buf swap move buf swap field-decode ;
: decoded= ( c-addr u c-addr2 u2 -- outcome flag ) 2>r decoded -rot 2r> compare 0= ;
T{ s" c%20d%25" s" c d%" decoded= -> outcome-ok true }T
T{ s" %" decoded rot drop -> 0 outcome-ok }T
T{ s" plain" s" plain" decoded= -> outcome-ok true }T
T{ s" %41%62%7f" s\" Ab\x7f" decoded= -> outcome-ok true }T
T{ s" %0a%00" s\" \n\x00" decoded= -> outcome-ok true }T
T{ s" %4A%4a" s" JJ" decoded= -> outcome-ok true }T
T{ buf 0 field-decode nip nip -> outcome-invalid }T
\ (A field without a % is given back as it is.)
: decoded-as ( c-addr u c-addr1 u1 -- n outcome ) 2>r decoded 2r> rot >r compare r> ;
T{ s" plain" s" plain" decoded-as -> 0 outcome-ok }T
T{ s" 1%41" s" 1A" decoded-as s" x%" decoded nip nip -> 0 outcome-ok outcome-invalid }T
\ ---- field-last: the text after the last space, all of a line without one
T{ s" a b cd" field-last s" cd" compare s" abc" field-last s" abc" compare -> 0 0 }T
T{ s" a " field-last nip s" " field-last nip s"  x" field-last s" x" compare -> 0 0 0 }T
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
: example ( -- rest-u f1 outcome f2 ) s" ab c%20d%25" field-next s" ab" compare 0= >r
  field-next field-decode >r s" c d%" compare 0= rot drop r> swap r> -rot ;
T{ example -> 0 true outcome-ok true }T
\ ---- field-append: what it writes is one field, and field-decode gives the text back.
create fields-out /slab allot   1 chars 2000 fields-out slab-init drop
: written ( c-addr u -- c-addr' u' )
  fields-out slab-clear fields-out field-append drop fields-out slab-data ;
T{ s" abc" written s" abc" compare s" a b%" written s" a%20b%25" compare -> 0 0 }T
T{ s" " written s" %" compare s" %" written s" %25" compare -> 0 0 }T
create all-bytes 256 allot  : bytes-all ( -- ) 256 0 do i all-bytes i + c! loop ; bytes-all
T{ all-bytes 256 written nip 256 2 35 * + = -> true }T
T{ all-bytes 256 written 2dup bl byte-index over = -rot field-decode -rot all-bytes 256 compare
   -> true outcome-ok 0 }T
create fields-full /slab allot   1 chars 4 fields-full slab-init drop
T{ s" ab cd" fields-full field-append -> outcome-full }T
fields-out slab-free  fields-full slab-free
bye
