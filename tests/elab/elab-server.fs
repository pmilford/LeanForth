\ The test server of bin/leanforth elab's corpus (tests/elab/elab_corpus.py): the seeds loaded
\ once, then each file elaborated in a process of its own, as one run of the command would.
\ Each line of standard input is a file's path, "json " and a path (--json), "strict " and a
\ path (--strict-axioms), "trust " and a path (--trust-imports), or "names " and
\ a path (then the names of the imported constants checked, a line each), each after any
\ number of "-DNAME=VALUE "; the reply is all the
\ run prints, on standard output, and its exit status plus 100 (fork-server.fs).
require ./fork-server.fs
\ With LF_MACHINE_CODE set LeanForth's words run as machine code, as the command runs them.
s" LF_MACHINE_CODE" getenv nip [if]
  require ../../src/load/elab-native.fs
  machine-code? 0= [if] .( elab-server.fs: no machine code) cr bye [then]
[else]
  require ../../src/load/elab.fs
[then]
lf-bridge-private order+
\ The server's own words are found first, whatever a file of src/cli calls one of its own
\ (.checked of 2026-12-24, elab-one of 2026-12-28).
get-order wordlist swap 1+ set-order definitions
: json-line ( c-addr u -- c-addr' u' )
  2dup s" json " string-prefix? if 5 /string true el el-json ! then ;
\ A name's parts joined by dots, as they are.
: .part ( id -- ) dup lf-name-tag@ 1 = if lf-name-text type else lf-name-payload .decimal then ;
: .name ( id -- ) dup lf-name-prefix@ ?dup if recurse ." ." then .part ;
: .checked-names ( -- )
  lf-input-count 0 ?do i ks-library? if ." checked " i lf-input-name .name cr then loop ;
: names-line ( c-addr u -- c-addr' u' flag )
  2dup s" names " string-prefix? dup if >r 6 /string r> then ;
: strict-line ( c-addr u -- c-addr' u' )
  2dup s" strict " string-prefix? if 7 /string true cli-strict-axioms! then ;
: trust-line ( c-addr u -- c-addr' u' )
  2dup s" trust " string-prefix? if 6 /string true el el-trust ! then ;
: defines ( c-addr u -- c-addr' u' )
  begin 2dup s" -D" string-prefix? while
    2dup bl byte-index >r over r@ define-arg r> 1+ /string repeat ;
: elab-one ( c-addr u -- )
  cli-start defines json-line strict-line trust-line names-line >r el el-file 2! ['] elab-file catch ?dup if stopped else 0 then 100 +
  r> if .checked-names then
  stdout flush-file drop (bye) ;
: serve ( -- )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2! seeds-loaded  ['] elab-one serve-lines ;
serve bye
