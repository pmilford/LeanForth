\ The same work done twice, by the Forth words and by their machine code, in two copies of
\ this process, and every call of every word compared (word-log.fs). As both are copies of
\ one process, addresses are equal too. Test-only.
\ Before it: lib/native/noted.fs, word-log.fs, then the files of src/ to be compared; then
\ false to log-on?, src/lib/native/translate.fs, src/lib/process.fs, scratch.fs and this
\ file, and words-both-ways, which makes the machine code (two-ways.fs: each copy first shows
\ that it runs what it is to run).
\   both-ways? ( xt -- flag )  xt ( -- ) printed the same, and all calls were the same;
\       the first words that differ are named
\   machine-text ( -- c-addr u )  what the machine code printed in the last comparison
\   .both-ways ( -- )  how many calls were compared so far, and of how many words
\   never-called ( xt -- )  xt ( c-addr u -- ) gets the name of each word not called

require ./two-ways.fs

s" words-forth" scratch-file 2constant forth-file
s" words-machine" scratch-file 2constant machine-file

\ ---- The log (word-log.fs) makes each word longer. The words that the product puts in place
\ of their calls are put there here too, their log with them: its cells do not count.
lf-native order+
4 constant log-cells   \ of one call: the word's number and the call, two cells each
64 constant logged-most
: logs ( end first -- n )
  0 -rot ?do i @ ['] log-in = i @ ['] log-out = or - cell +loop ;
: short-without? ( xt n -- flag )   \ body.fs's short?, but for the log
  {: xt n :}  xt logged-most cells ['] body-scan catch if 2drop false exit then
  dup if drop xt >body {: end first :}
    end first - cell /  end first logs log-cells * -  n <= then ;
' short-without? ' short? replace-word
previous

\ ---- In a copy: the work's text and then the log go to a file.
defer both-ways-work ( -- )
: work-caught ( -- )   \ (a THROW is printed, as it must be the same one)
  log-clear ['] both-ways-work catch ?dup if ." THROW " . cr clearstack then ;
: log-written ( fid -- )
  log-sums log-words 1+ 2* cells 2 pick write-file throw close-file throw ;
: copy-does ( c-addr u -- )   \ the file's name
  w/o create-file throw >r  ['] work-caught r@ outfile-execute  r> log-written ;
: in-a-copy ( xt c-addr u -- status )
  process-fork ?dup if nip nip nip process-ended exit then
  \ xt ( -- ) says which way. (Not within CATCH, which is a word of ours and may itself be
  \ machine code: the end of its call would be there no more.)
  rot execute  ['] copy-does catch process-end ;

\ ---- The two files compared: the text, then the words whose sums differ.
defer code-copy ( -- )   ' as-code is code-copy   \ (a test plants a fault there)
variable first-status   \ (not on the stack: both copies begin with the same depth)
2variable machine-got   machine-got off   machine-got cell+ off
create ever log-most allot   ever log-most erase
variable calls-ever   variable differ
: log-bytes ( -- n ) log-words 1+ 2* cells ;
: file-parts ( c-addr u -- text u' log )   \ the log is the end of the file
  slurp-file log-bytes - 2dup + ;
: log-entry ( log k -- sum calls ) 2* cells + 2@ ;
: word-differs ( calls1 calls2 k -- )
  1 differ +!  differ @ 6 < if
    log-name type ."  differs, calls: " swap . . cr
  else drop 2drop then ;
: word-compared ( log1 log2 k -- )
  {: k :} k log-entry rot k log-entry {: s2 c2 s1 c1 :}
  c1 if 1 ever k + c! then
  s1 s2 <> c1 c2 <> or if c1 c2 k word-differs then ;
: logs-compared ( log1 log2 -- )
  0 differ !  over 0 log-entry nip calls-ever +!
  log-words 1+ 1 ?do 2dup i word-compared loop
  0 log-entry rot 0 log-entry d= 0= if 1 differ +! then ;
: machine-text ( -- c-addr u ) machine-got 2@ ;
: files-same? ( -- flag )
  machine-got cell+ @ ?dup if free throw then
  forth-file file-parts machine-file file-parts {: a u log1 b v log2 :}
  b v machine-got 2!  log1 log2 logs-compared
  a u b v compare 0= differ @ 0= and  a free throw ;
: both-ways? ( xt -- flag )
  is both-ways-work
  ['] as-forth forth-file in-a-copy first-status !
  ['] code-copy machine-file in-a-copy first-status @ or if false else files-same? then ;
: ever# ( -- n ) 0 log-words 1+ 1 ?do ever i + c@ + loop ;
: .both-ways ( -- )
  calls-ever @ . ." calls the same both ways, of " ever# . ." words of " log-words . cr ;
: never-called ( xt -- )
  log-words 1+ 1 ?do ever i + c@ 0= if i log-name 2 pick execute then loop drop ;
