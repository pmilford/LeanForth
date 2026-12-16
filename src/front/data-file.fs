\ The framing of LeanForth's data files (the elaboration data of
\ front/elab-data.fs, the syntax data of syntax/grammar.fs): NDJSON whose
\ first line is a header {"KEY":{...}} naming its format, the pinned Lean,
\ the export it belongs to and the SHA-256 of every later line with its
\ line feed; each later line one record {"KIND":{...}}. A reader record
\ (/dfile, inside its caller's context record) holds the JSON view first
\ (so a record's address is its view's), the line reader, the running
\ SHA-256 and why a read failed: an error code and the line. The codes
\ below are shared, so both files report a framing failure by the same
\ number (docs/programming/ELABORATION_DATA.md, "Errors"); each caller
\ numbers its own after them and keeps the texts. Untrusted and
\ fail-closed; LeanForth-specific (its header's members).
\
\ dfile-views ( lines depth tokens df -- outcome ) prepares the reader (lines
\ of at most lines bytes) and the JSON view (nesting depth, tokens a line);
\ dfile-close ( df -- ) frees both on every path. dfile-read ( c-addr u
\ spec df -- outcome ) reads a whole file as the spec (/dfile-spec) says:
\ the header (its key, error 5; its format, 6; its format_version unless
\ the spec has none, 7 and unsupported; then the spec's own check of the
\ header object), each record (one member whose value is an object, 10;
\ a kind the spec's kind word knows, 11; tallied, then read by the
\ spec's reader), then the numbers of each kind (20) and the SHA-256 of the
\ records (21). Header members for the spec's check: dfile-lean ( object
\ df -- outcome ) lean_version and lean_githash the pinned Lean's (8,
\ unsupported); dfile-hash ( object df -- outcome ) records_sha256, 64
\ lowercase hexadecimal digits (10), kept; dfile-export? ( object sha df
\ -- flag ) export_sha256 the hexadecimal of the 32 bytes at sha;
\ dfile-hash-text ( object df -- c-addr u true | false ) and dfile-hash-keep
\ ( c-addr u df -- ) the parts of dfile-hash. Members: dfile-member ( object
\ key df -- index true | false ), dfile-string ( object key df -- c-addr u
\ true | false ) with key a counted string; dfile-fields ( object rows
\ record df -- outcome ) reads members into a record by rows (below).
\ dfile-fail ( code outcome df -- outcome ) records code at the current
\ line, dfile-bad ( code df -- outcome ) as invalid; dfile-code ( df --
\ addr ) and dfile-at ( df -- addr ) hold them.
\ No state of its own: a caller's record is single-threaded.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/bytes.fs
require ../lib/bounds.fs
require ../lib/outcome.fs
require ../lib/json.fs
require ../lib/sha256.fs
require ../import/manifest.fs

begin-structure /dfile
  /json +field dfile-json              \ first: a record's address is its view's
  /reader +field dfile-reader
  /sha256 +field dfile-sha
  sha-digest-bytes chars +field dfile-digest
  sha-digest-bytes 2* chars +field dfile-hex        \ a SHA-256 as text
  sha-digest-bytes 2* chars +field dfile-wanted     \ the header's records_sha256
  field: dfile-code                                 \ why a read failed, or 0
  field: dfile-at                                   \ the line it failed at
end-structure
\ What a file's lines hold, for dfile-read: the header's key, format and
\ format_version (counted strings; version 0: the check reads it), the
\ check of the header ( object -- outcome ), the number of a record kind
\ ( c-addr u -- k true | false ), the reader of a record ( object k --
\ outcome ), and the cells of the numbers of each kind read and expected
\ ( -- counts expected n ).
begin-structure /dfile-spec
  field: dfs-key   field: dfs-format   field: dfs-version   field: dfs-header
  field: dfs-kind   field: dfs-record   field: dfs-counts
end-structure

1 constant dfile-e-file   2 constant dfile-e-line   3 constant dfile-e-long
4 constant dfile-e-json   5 constant dfile-e-header   6 constant dfile-e-format
7 constant dfile-e-version   8 constant dfile-e-lean   9 constant dfile-e-export
10 constant dfile-e-malformed   11 constant dfile-e-kind   20 constant dfile-e-count
21 constant dfile-e-sha   22 constant dfile-e-room

: dfile-fail ( code outcome df -- outcome )
  dup dfile-reader reader-line# over dfile-at ! rot swap dfile-code ! ;
: dfile-bad ( code df -- outcome ) outcome-invalid swap dfile-fail ;
: dfile-must ( flag code outcome df -- outcome )
  >r rot if 2drop r> drop outcome-ok else r> dfile-fail then ;
: dfile-line-why ( outcome -- code )
  outcome-full = if dfile-e-long else dfile-e-line then ;
: dfile-unread ( outcome df -- outcome )
  >r dup dfile-line-why swap r@ dfile-fail 1 r> dfile-at +! ;
: dfile-next-line ( df -- c-addr u outcome )
  dup >r dfile-reader reader-line dup ok? if r> drop else r> dfile-unread then ;
: dfile-parse ( c-addr u df -- outcome )
  >r r@ dfile-json json-parse dup ok? if r> drop
  else dfile-e-json swap r> dfile-fail then ;
: dfile-record-line ( c-addr u df -- outcome )
  >r 2dup r@ dfile-sha sha256-line r> dfile-parse ;
: dfile-open ( c-addr u df -- outcome )
  0 over dfile-code ! 0 over dfile-at ! dup dfile-sha
  sha256-init >r r@ dfile-reader reader-open
  dup ok? if r> drop else dfile-e-file swap r> dfile-fail then ;
: dfile-views ( lines depth tokens df -- outcome )
  >r reader-strict r@ dfile-reader reader-rules! rot 4096 swap r@ dfile-reader reader-init
  dup ok? 0= if nip nip r> drop exit then drop swap r@ dfile-json json-init
  dup ok? if swap r> dfile-json json-token-limit ! else nip r> drop then ;
: dfile-close ( df -- )
  dup dfile-reader dup reader-close drop reader-free dfile-json json-free ;

\ ---- Members.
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
: dfile-lean ( object df -- outcome )
  tuck dfile-lean? swap >r dfile-e-lean outcome-unsupported r> dfile-must ;
: dfile-sha-hex ( sha df -- c-addr u )
  dfile-hex dup >r sha256-hex r> sha-digest-bytes 2* ;
: dfile-export? ( object sha df -- flag )
  tuck dfile-sha-hex 2>r c" export_sha256" swap 2r> dfile-text= ;
: dfile-hash-text ( object df -- c-addr u true | false )
  c" records_sha256" swap dfile-string 0= if false exit then
  2dup sha-digest-bytes 2* hex-text? if true else 2drop false then ;
: dfile-hash-keep ( c-addr u df -- ) dfile-wanted swap move ;
: dfile-hash ( object df -- outcome )
  tuck dfile-hash-text if rot dfile-hash-keep outcome-ok
  else dfile-e-malformed swap dfile-bad then ;
: dfile-hash-same? ( df -- flag )
  >r r@ dfile-digest r@ dfile-sha sha256-final r@ dfile-digest r@ dfile-hex sha256-hex
  r@ dfile-hex sha-digest-bytes 2* r> dfile-wanted over compare 0= ;

\ ---- Fields: rows that read an object's members into a record, each a
\ reader ( index -- x outcome ), the offset x is stored at, and the
\ member's key (a counted string, aligned); a 0 ends them. A member the
\ object lacks is read as index -1 (a reader of an optional member takes
\ it; the others refuse it). Read in order while ok.
: dfile-index ( object key df -- index ) dfile-member 0= if -1 then ;
: dfile-row ( object row df -- x outcome )
  >r dup 2 cells + rot swap r> dfile-index swap @ execute ;
: dfile-store ( x row record -- ) swap cell+ @ + ! ;
: dfile-field ( object record df row -- object record df outcome )
  >r 2 pick r@ 2 pick dfile-row ok-then?
  if r> 3 pick dfile-store outcome-ok else r> drop then ;
: dfile-fields ( object rows record df -- outcome )
  rot begin dup @ while >r r@ dfile-field ok-then? 0= if r> drop nip nip exit then
    r> 2 cells + counted-next repeat 2drop 2drop outcome-ok ;

\ ---- A whole file (dfile-read): the header, the records, the ends.
: dfile-line ( df -- outcome )
  dup >r dfile-next-line ok-then2? if r@ dfile-parse then r> drop ;
: dfile-key? ( key df -- flag )
  dup dfile-wrapped? if 1 swap dfile-json json-text@
  rot count compare 0= else 2drop false then ;
: dfile-keyed ( spec df -- outcome )
  swap dfs-key @ over dfile-key? if drop outcome-ok
  else dfile-e-header swap dfile-bad then ;
: dfile-text-of= ( object key text df -- flag ) swap count dfile-text= ;
: dfile-format ( spec df -- outcome )
  >r dfs-format @ 2 c" format" rot r@ dfile-text-of=
  dfile-e-format outcome-invalid r> dfile-must ;
: dfile-version ( spec df -- outcome )
  >r dfs-version @ ?dup 0= if r> drop outcome-ok exit then
  2 c" format_version" rot r@ dfile-text-of=
  dfile-e-version outcome-unsupported r> dfile-must ;
: dfile-checked ( spec df -- outcome ) drop 2 swap dfs-header @ execute ;
: dfile-head ( spec df -- outcome )
  dup dfile-line ['] dfile-keyed ok-with2
  ['] dfile-format ok-with2 ['] dfile-version ok-with2
  ['] dfile-checked ok-with2 nip nip ;
: dfile-kind ( spec df -- k true | false )
  1 swap dfile-json json-text@ rot dfs-kind @ execute ;
: dfile-tally ( k spec -- ) dfs-counts @ execute 2drop cell-tally ;
: dfile-dispatch ( spec k -- outcome )
  2dup swap dfile-tally 2 swap rot dfs-record @ execute ;
: dfile-record ( spec df -- outcome )
  dup dfile-wrapped? 0= if nip dfile-e-malformed swap dfile-bad exit then
  2dup dfile-kind if nip dfile-dispatch else nip dfile-e-kind swap dfile-bad then ;
: dfile-line-of ( spec df -- spec df outcome )
  dup dfile-next-line ok-then2? if 2 pick dfile-record-line then ;
: dfile-records ( spec df -- outcome )
  begin dup dfile-reader reader-more? while
    dfile-line-of ['] dfile-record ok-with2 dup ok? 0= if nip nip exit then drop
  repeat 2drop outcome-ok ;
: dfile-counted? ( spec -- flag ) dfs-counts @ execute cells tuck compare 0= ;
: dfile-ends ( spec df -- outcome )
  over dfile-counted? 0= if nip dfile-e-count swap dfile-bad exit then
  nip dup dfile-hash-same? if drop outcome-ok else dfile-e-sha swap dfile-bad then ;
: dfile-read ( c-addr u spec df -- outcome )
  2swap 2 pick dfile-open ['] dfile-head ok-with2 ['] dfile-records ok-with2
  ['] dfile-ends ok-with2 nip nip ;

base !   \ the BASE this file was loaded with
