\ The test server of bin/leanforth elab's corpus (tests/cli/elab_corpus.py): the seeds loaded
\ once, then each file elaborated in a process of its own, as one run of the command would.
\ Each line of standard input is a file's path, or "json " and a path; the reply is all the
\ run prints, on standard output, and its exit status, that of an orphan the caller (a child
\ subreaper) reaps: the child between forks once more and ends at once.
require unix/libc.fs
require ../../src/load/elab.fs
lf-bridge-private order+
create line 4096 chars allot
: json-line ( c-addr u -- c-addr' u' )
  2dup s" json " string-prefix? if 5 /string true el el-json ! then ;
: elab-one ( c-addr u -- )
  json-line el el-file 2! ['] elab-file catch ?dup if stopped else 0 then 100 +
  stdout flush-file drop (bye) ;
: elab-forked ( c-addr u -- )
  fork() 0= if fork() 0= if elab-one then 0 (bye) then 2drop ;
: serve ( -- )
  s" LEANFORTH_SEEDS" getenv el el-seeds 2! seeds-loaded ." ready" cr stdout flush-file drop
  begin line 4096 stdin read-line throw while line swap elab-forked repeat drop ;
serve bye
