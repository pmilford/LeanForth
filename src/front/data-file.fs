\ The framing of LeanForth's data files (the elaboration data of
\ front/elab-data.fs, the syntax data of syntax/grammar.fs): NDJSON whose
\ first line is a header {"KEY":{...}} naming its format, the pinned Lean,
\ the export it belongs to and the SHA-256 of every later line with its
\ line feed; each later line one record {"KIND":{...}}. A reader record
\ (/dfile, inside its caller's context record) holds the line reader, the
\ JSON view, the running SHA-256 and why a read failed: an error code and
\ the line. The codes below are shared, so both files report a framing
\ failure by the same number (docs/programming/ELABORATION_DATA.md,
\ "Errors"); each caller numbers its own after them and keeps the texts.
\ Untrusted and fail-closed; LeanForth-specific (its header's members).
\
\ dfile-views ( lines depth tokens df -- outcome ) prepares the reader (lines
\ of at most lines bytes) and the JSON view (nesting depth, tokens a line);
\ dfile-open ( c-addr u df -- outcome ) opens the file and starts the hash;
\ dfile-close ( df -- ) frees both on every path. dfile-next-line ( df -- c-addr
\ u outcome ) the next line (a line that cannot be read is the one after
\ the last read: errors 2 and 3); dfile-parse ( c-addr u df -- outcome ) one
\ JSON value (error 4); dfile-record-line ( c-addr u df -- outcome ) a record
\ line, hashed before it is parsed (parsing decodes in place). dfile-wrapped?
\ ( df -- flag ): the line parsed is one member whose value is an object
\ (key at token 1, value at token 2). Members: dfile-member ( object key df --
\ index true | false ) and dfile-string ( object key df -- c-addr u true |
\ false ) with key a counted string; dfile-text= ( object key df c-addr u --
\ flag ) a string member equal to c-addr u. Header members: dfile-lean? ( object df
\ -- flag ) lean_version and lean_githash the pinned Lean's; dfile-export?
\ ( object sha df -- flag ) export_sha256 the hexadecimal of the 32 bytes at
\ sha; dfile-hash-text ( object df -- c-addr u true | false ) records_sha256 if
\ 64 lowercase hexadecimal digits; dfile-hash-keep ( c-addr u df -- ) keeps
\ it; dfile-hash-same? ( df -- flag ) at the end: the lines read hash to it.
\ dfile-fail ( code outcome df -- outcome ) records code at the current line;
\ dfile-code ( df -- addr ) and dfile-at ( df -- addr ) hold them.
\ No state of its own: a caller's record is single-threaded.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/bytes.fs
require ../lib/json.fs
require ../lib/sha256.fs
require ../import/manifest.fs

begin-structure /dfile
  /reader +field dfile-reader
  /json +field dfile-json
  /sha256 +field dfile-sha
  sha-digest-bytes chars +field dfile-digest
  sha-digest-bytes 2* chars +field dfile-hex        \ a SHA-256 as text
  sha-digest-bytes 2* chars +field dfile-records    \ the header's records_sha256
  field: dfile-code                                 \ why a read failed, or 0
  field: dfile-at                                   \ the line it failed at
end-structure

1 constant dfile-e-file   2 constant dfile-e-line   3 constant dfile-e-long
4 constant dfile-e-json   5 constant dfile-e-header   6 constant dfile-e-format
7 constant dfile-e-version   8 constant dfile-e-lean   9 constant dfile-e-export
10 constant dfile-e-malformed   11 constant dfile-e-kind   20 constant dfile-e-count
21 constant dfile-e-sha   22 constant dfile-e-room

: dfile-fail ( code outcome df -- outcome )
  dup dfile-reader reader-line# over dfile-at ! rot swap dfile-code ! ;
: dfile-line-why ( outcome -- code ) outcome-full = if dfile-e-long else dfile-e-line then ;
: dfile-unread ( outcome df -- outcome )
  >r dup dfile-line-why swap r@ dfile-fail 1 r> dfile-at +! ;
: dfile-next-line ( df -- c-addr u outcome )
  dup >r dfile-reader reader-line dup ok? if r> drop else r> dfile-unread then ;
: dfile-parse ( c-addr u df -- outcome )
  >r r@ dfile-json json-parse dup ok? if r> drop else dfile-e-json swap r> dfile-fail then ;
: dfile-record-line ( c-addr u df -- outcome ) >r 2dup r@ dfile-sha sha256-line r> dfile-parse ;
: dfile-open ( c-addr u df -- outcome )
  dup dfile-sha sha256-init >r r@ dfile-reader reader-open
  dup ok? if r> drop else dfile-e-file swap r> dfile-fail then ;
: dfile-views ( lines depth tokens df -- outcome )
  >r reader-strict r@ dfile-reader reader-rules!  rot 4096 swap r@ dfile-reader reader-init
  dup ok? 0= if nip nip r> drop exit then drop
  swap r@ dfile-json json-init dup ok? if swap r> dfile-json json-token-limit ! else nip r> drop then ;
: dfile-close ( df -- ) dup dfile-reader dup reader-close drop reader-free dfile-json json-free ;

: dfile-wrapped? ( df -- flag )
  dfile-json >r 0 json-object r@ json-items-of if 1 = else false then
  if 2 r> json-object json-kind-at? else r> drop false then ;
: dfile-member ( object key df -- index true | false ) dfile-json >r swap r> json-find ;
: dfile-string ( object key df -- c-addr u true | false )
  dup >r dfile-member if r> dfile-json json-string-of else r> drop false then ;
: dfile-text= ( object key df c-addr u -- flag )
  2>r dfile-string if 2r> compare 0= else 2r> 2drop false then ;
: dfile-lean? ( object df -- flag )
  2dup c" lean_version" swap pinned-lean-version dfile-text=
  -rot c" lean_githash" swap pinned-lean-githash dfile-text= and ;
: dfile-sha-hex ( sha df -- c-addr u ) dfile-hex dup >r sha256-hex r> sha-digest-bytes 2* ;
: dfile-export? ( object sha df -- flag )
  tuck dfile-sha-hex 2>r c" export_sha256" swap 2r> dfile-text= ;
: dfile-hash-text ( object df -- c-addr u true | false )
  c" records_sha256" swap dfile-string 0= if false exit then
  2dup sha-digest-bytes 2* hex-text? if true else 2drop false then ;
: dfile-hash-keep ( c-addr u df -- ) dfile-records swap move ;
: dfile-hash-same? ( df -- flag )
  >r r@ dfile-digest r@ dfile-sha sha256-final r@ dfile-digest r@ dfile-hex sha256-hex
  r@ dfile-hex sha-digest-bytes 2* r> dfile-records over compare 0= ;

base !   \ the BASE this file was loaded with
