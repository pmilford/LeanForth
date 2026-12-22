\ The test server of bin/leanforth elab's corpus (tests/cli/elab_corpus.py): the seeds loaded
\ once, then each file elaborated in a process of its own, as one run of the command would.
\ Each line of standard input is a file's path, "json " and a path (--json), "strict " and a
\ path (--strict-axioms), or "names " and
\ a path (then the names of the imported constants checked, a line each), each after any
\ number of "-DNAME=VALUE "; the reply is all the
\ run prints, on standard output, and its exit status, that of an orphan the caller (a child
\ subreaper) reaps: the child between forks once more and ends at once. The caller starts the
\ server with SIGCHLD ignored, so that the system collects that child.
require unix/libc.fs
require ../../src/load/elab.fs
lf-bridge-private order+
create line 4096 chars allot
: json-line ( c-addr u -- c-addr' u' )
  2dup s" json " string-prefix? if 5 /string true el el-json ! then ;
\ A name's parts joined by dots, as they are.
: .part ( id -- ) dup lf-name-tag@ 1 = if lf-name-text type else lf-name-payload .decimal then ;
: .name ( id -- ) dup lf-name-prefix@ ?dup if recurse ." ." then .part ;
: .checked ( -- )
  lf-input-count 0 ?do i ks-library? if ." checked " i lf-input-name .name cr then loop ;
: names-line ( c-addr u -- c-addr' u' flag )
  2dup s" names " string-prefix? dup if >r 6 /string r> then ;
: strict-line ( c-addr u -- c-addr' u' )
  2dup s" strict " string-prefix? if 7 /string true cli-strict-axioms! then ;
: defines ( c-addr u -- c-addr' u' )
  begin 2dup s" -D" string-prefix? while
    2dup bl byte-index >r over r@ define-arg r> 1+ /string repeat ;
: elab-one ( c-addr u -- )
  cli-start defines json-line strict-line names-line >r el el-file 2! ['] elab-file catch ?dup if stopped else 0 then 100 +
  r> if .checked then
  stdout flush-file drop (bye) ;
: elab-forked ( c-addr u -- )
  fork() 0= if fork() 0= if elab-one then 0 (bye) then 2drop ;
: serve ( -- )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2! seeds-loaded ." ready" cr stdout flush-file drop
  begin line 4096 stdin read-line throw while line swap elab-forked repeat drop ;
serve bye
