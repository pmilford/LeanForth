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
\ true | false ) with key a counted string; dfile-fields ( rows object
\ df -- outcome ) reads members into the record at dfile-into by rows
\ (below; a row's reader must not call it again).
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
  field: dfile-spec                                 \ dfile-read's spec (below)
  2 cells +field dfile-file                         \ dfile-read's file name
  field: dfile-obj                                  \ dfile-fields' object
  field: dfile-into                                 \ dfile-fields' record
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
\ outcome, recorded with code when it is not ok; ok when flag, else invalid
\ (dfile-must) or unsupported (dfile-needs) with code.
: dfile-or ( outcome code df -- outcome )
  >r over ok? if drop r> drop else swap r> dfile-fail then ;
: dfile-must ( df flag code -- outcome )
  swap if 2drop outcome-ok else swap dfile-bad then ;
: dfile-needs ( df flag code -- outcome )
  swap if 2drop outcome-ok else swap outcome-unsupported swap dfile-fail then ;
: dfile-unread ( outcome df -- outcome ) \ at the line it could not read
  >r dup outcome-full = if dfile-e-long else dfile-e-line then
  swap r@ dfile-fail 1 r> dfile-at +! ;
: dfile-next-line ( df -- c-addr u outcome )
  dup >r dfile-reader reader-line dup ok? if r> drop else r> dfile-unread then ;
: dfile-parse ( c-addr u df -- outcome )
  dup >r dfile-json json-parse dfile-e-json r> dfile-or ;
: dfile-record-line ( c-addr u df -- outcome )
  >r 2dup r@ dfile-sha sha256-line r> dfile-parse ;
: dfile-open ( df -- outcome )
  0 over dfile-code ! 0 over dfile-at ! dup dfile-sha sha256-init
  >r r@ dfile-file 2@ r@ dfile-reader reader-open dfile-e-file r> dfile-or ;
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
: dfile-text ( object key df -- c-addr u ) dfile-string 0= if 0 0 then ; \ none: empty
: dfile-lean? ( object df -- flag )
  2dup c" lean_version" swap dfile-text pinned-lean-version compare 0= >r
  c" lean_githash" swap dfile-text pinned-lean-githash compare 0= r> and ;
: dfile-lean ( object df -- outcome ) tuck dfile-lean? dfile-e-lean dfile-needs ;
: dfile-sha-hex ( sha df -- c-addr u ) dfile-hex tuck sha256-hex sha-digest-bytes 2* ;
: dfile-export? ( object sha df -- flag )
  tuck dfile-sha-hex 2>r c" export_sha256" swap dfile-text 2r> compare 0= ;
: dfile-hash-text ( object df -- c-addr u true | false )
  c" records_sha256" swap dfile-string 0= if false exit then
  2dup sha-digest-bytes 2* hex-text? if true else 2drop false then ;
: dfile-hash-keep ( c-addr u df -- ) dfile-wanted swap move ;
: dfile-hash ( object df -- outcome )
  tuck dfile-hash-text if rot dfile-hash-keep outcome-ok
  else dfile-e-malformed swap dfile-bad then ;
: dfile-hash-same? ( df -- flag ) \ the records' SHA-256 is the header's
  dup dfile-digest over dfile-sha sha256-final
  dup >r dfile-digest r@ dfile-sha-hex r> dfile-wanted over compare 0= ;

\ ---- Fields: rows that read an object's members into a record, each a
\ reader ( index -- x outcome ), the offset x is stored at, and the
\ member's key (a counted string, aligned); a 0 ends them. A member the
\ object lacks is read as index -1 (a reader of an optional member takes
\ it; the others refuse it). Read in order while ok, into the record at
\ dfile-into.
: dfile-index ( object key df -- index ) dfile-member 0= if -1 then ;
: dfile-row ( row df -- x outcome )
  >r dup 2 cells + r@ dfile-obj @ swap r> dfile-index swap @ execute ;
: dfile-slot ( row df -- a-addr ) dfile-into @ swap cell+ @ + ;
: dfile-field ( row df -- outcome ) 2dup dfile-slot >r dfile-row r> swap ok-store ;
: dfile-fields ( rows object df -- outcome )
  tuck dfile-obj ! begin over @ while 2dup dfile-field ok-then? 0= if nip exit then
    swap 2 cells + counted-next swap repeat 2drop outcome-ok ;

\ ---- A whole file (dfile-read): steps ( df -- outcome ) in turn, the
\ header's (object 2: the value of its one member) then the records'.
: dfile-then ( df xt -- outcome ) \ the next line, then xt ( c-addr u df -- outcome )
  >r dup >r dfile-next-line ok-then2? if r> r> execute else r> r> 2drop then ;
: dfile-line ( df -- outcome ) ['] dfile-parse dfile-then ;
: dfile-key? ( df -- flag )
  dup dfile-wrapped? 0= if drop false exit then
  >r r@ dfile-spec @ dfs-key @ count 1 r> dfile-json json-text@ compare 0= ;
: dfile-keyed ( df -- outcome ) dup dfile-key? dfile-e-header dfile-must ;
: dfile-is? ( df key text -- df flag ) \ the header's member key is text (counted)
  >r over >r 2 swap r> dfile-text r> count compare 0= ;
: dfile-format ( df -- outcome )
  c" format" over dfile-spec @ dfs-format @ dfile-is? dfile-e-format dfile-must ;
: dfile-version ( df -- outcome ) \ unless the spec has none
  dup dfile-spec @ dfs-version @ ?dup 0= if drop outcome-ok exit then
  c" format_version" swap dfile-is? dfile-e-version dfile-needs ;
: dfile-checked ( df -- outcome ) 2 swap dfile-spec @ dfs-header @ execute ;
: dfile-kind ( df -- k true | false )
  >r 1 r@ dfile-json json-text@ r> dfile-spec @ dfs-kind @ execute ;
: dfile-tally ( k spec -- ) dfs-counts @ execute 2drop cell-tally ;
: dfile-on ( k spec -- outcome ) 2dup dfile-tally dfs-record @ >r 2 swap r> execute ;
: dfile-record ( df -- outcome )
  dup dfile-wrapped? 0= if dfile-e-malformed swap dfile-bad exit then
  dup dfile-kind 0= if dfile-e-kind swap dfile-bad exit then
  swap dfile-spec @ dfile-on ;
: dfile-records ( df -- outcome )
  begin dup dfile-reader reader-more? while dup ['] dfile-record-line dfile-then
    ['] dfile-record ok-with ok-then? 0= if exit then repeat drop outcome-ok ;
: dfile-counted? ( df -- flag ) dfile-spec @ dfs-counts @ execute cells tuck compare 0= ;
: dfile-counts ( df -- outcome ) dup dfile-counted? dfile-e-count dfile-must ;
: dfile-same ( df -- outcome ) dup dfile-hash-same? dfile-e-sha dfile-must ;
create dfile-steps  ' dfile-open , ' dfile-line , ' dfile-keyed , ' dfile-format ,
  ' dfile-version , ' dfile-checked , ' dfile-records , ' dfile-counts ,
  ' dfile-same , 0 ,
: dfile-read ( c-addr u spec df -- outcome )
  tuck dfile-spec ! dup >r dfile-file 2! r> dfile-steps outcome-steps ;

base !   \ the BASE this file was loaded with
