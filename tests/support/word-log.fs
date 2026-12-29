\ Every call of a word, and what it had and gave: a log of two numbers a word, to compare
\ LeanForth's words as Forth and as machine code (tests/cli/words-both-ways.fs). Included
\ before the files whose words are to be logged, after lib/native/noted.fs.
\
\ It puts its own : ; and EXIT before Gforth's. Each colon word that a file under src/ then
\ defines tells the log its number when it begins and when it ends, and the log mixes that
\ number, the depth of the data stack and its upper items into the word's sum, and into
\ one sum of all words in the order of their calls. So two runs of one program have equal
\ sums only when every word was called equally often, in the same order, with equal items,
\ and gave equal ones. (Addresses are items too: compare two copies of one process.)
\ Not logged: words made by EVALUATE (those that macro: puts in place: their users are
\ logged), :NONAME, and what a word writes to memory until some word reads it.
\   log-words ( -- n )   how many words are logged; numbers from 1 to n
\   log-sum ( k -- a-addr )  calls and sum of word k; of 0, all of them
\   log-name ( k -- c-addr u )   log-clear ( -- )

16384 constant log-most   \ words
create log-sums log-most 2* cells allot
create log-names log-most cells allot
variable log-words-used
0 value log-now   \ the number of the word being defined, or 0
: log-words ( -- n ) log-words-used @ ;
: log-sum ( k -- a-addr ) 2* cells log-sums + ;
: log-name ( k -- c-addr u ) cells log-names + @ name>string ;
: log-clear ( -- ) log-sums log-most 2* cells erase ;
log-clear
: log-mix ( x a-addr -- )
  cell+ dup @ rot xor 1099511628211 * dup 29 rshift xor swap ! ;
: log-count ( k -- ) log-sum 1 swap +! ;
\ x into the sum of word k, and into that of all.
: log-item ( k x -- k ) 2dup swap log-sum log-mix 0 log-sum log-mix ;
6 constant log-items
: log-state ( i*x k mark -- i*x )
  over + log-item  depth 1- log-item
  depth 1- log-items min 0 ?do i 1+ pick log-item loop drop ;
: log-in ( i*x k -- i*x ) dup log-count  0 log-count  1000003 log-state ;
: log-out ( i*x k -- i*x ) 2000003 log-state ;
: log-word+ ( nt -- k )
  1 log-words-used +!  log-words log-most = abort" word-log.fs: too many words"
  log-words cells log-names + !  log-words ;
true value log-on?   \ false: what is loaded now is not logged
: log-file? ( -- flag )
  source-id 0> log-on? and if sourcefilename s" src/" search nip nip else false then ;
: : ( "name" -- colon-sys )
  : log-file? if latestnt log-word+ dup to log-now postpone literal postpone log-in
  else 0 to log-now then ;
: log-end ( -- ) log-now ?dup if postpone literal postpone log-out then ;
: exit ( -- ) log-end postpone exit ; immediate
: ; ( colon-sys -- ) log-end 0 to log-now postpone ; ; immediate
