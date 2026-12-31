\ bin/leanforth run: a Lean function from a seed, compiled to Forth and
\ run on arguments from the command line, its result printed as Lean's
\ #eval prints it (docs/user/RUN.md). The entry of the command
\ (scripts/leanforth-run.sh loads the runtime word set first, then this
\ file, and evaluates `il-run 100 + (bye)`). Untrusted: a run is a program run, never
\ evidence for a proof.
\
\   run [--lean-path DIR] [--seed FILE]... [--no-init] [--stats] [--missing] [--verbose]
\       [--keep-going] [--trace-stop] NAME ARG...
\ (--lean-path DIR, the folder of the module files an import reads, is the launcher's:
\ scripts/leanforth-run.sh puts DIR first in LEAN_PATH and passes the rest here.)
\
\ The seeds are loaded in the order given (docs/development/SEED.md). The
\ function's Lean signature is its Y record: its argument and result
\ types are among Nat Int Bool String Char UInt8 UInt16 UInt32 UInt64
\ USize Unit and List, Array, Option and Prod of them; a type argument
\ (`type`) is passed erased, with no ARG. An ARG is written as Lean
\ writes the value (`[1, 2]`, `#[1]`, `some 3`, `(1, true)`, `'a'`),
\ but a String at the top is its own text, unquoted. Exit status: 0 the
\ result printed (or, with no NAME, the seeds loaded), 2 a type or value
\ run cannot read or print, 3 a resource limit (the heap, the
\ dictionary), 4 a malformed command line, seed or ARG, or a NAME with no
\ signature, 5 the run THROWs (a runtime word not written yet, a panic, an
\ exception of Lean's interpreter, whose text goes to standard error) or
\ a constant's initialiser failed (the initialisation stops at the first
\ failure and the run before NAME, as Lean's main does; --verbose and --stats
\ name the one that failed). --keep-going, a development aid that departs from
\ Lean on purpose, runs every initialiser after a failed one too and lists each
\ failure (with --verbose or --stats); the run still exits 5 and never runs NAME.
\ --no-init (for measuring the compilation) skips the initialisation and, with a
\ NAME, exits 5 without running it. --trace-stop (a development aid, part P3c) prints,
\ when NAME's run THROWs, the Lean declarations on the return path at the THROW,
\ innermost first: the call chain to a runtime word not written yet.
\
\ Example (docs/user/RUN.md):
\   bin/leanforth run --seed tests/il/fixtures/run.seed sumTo 10   \ prints 55
\
\ State: a run record for the one run of a process. --trace-stop also sets Gforth's
\ store-backtrace, a DEFER that every thread shares, while NAME runs, and gives it back
\ after, a THROW too (review tr-p3c L3): a thread that THROWs meanwhile keeps its first.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/module.fs
require ../lib/outcome.fs
require ../lib/bytes.fs
require ../lib/fields.fs
require ../lib/decimal.fs
require ../lib/xt-table.fs
require ./il.fs
require ./decls.fs
require ./load.fs
require ./load-indexed.fs
require ./image.fs

lf-il-private module-open
rt-needs obj-tag ctor-get alloc-ctor ctor-set mk-string-unchecked string-cstr string-size
rt-needs array-get-size array-fget mk-empty-array-with-capacity array-push dec
rt-needs box-uint64 unbox-uint64 box-usize unbox-usize box unbox scalar?
rt-needs cstr-to-nat cstr-to-int nat>decimal int>decimal nat-dec-le ptr-tag
rt-needs options-ready io-mark-end-initialization init-task-manager finalize-task-manager
rt-needs tag-mpz tag-string tag-array rt-exception caught-text
-4440 constant run-throw-base
\ THROW the exit status n of a run that cannot go on; with a message.
: stop ( n -- ) run-throw-base swap - throw ;
: run-fail ( c-addr u n -- ) >r ." leanforth run: " type cr r> stop ;
: bad-arg ( -- ) s" an argument does not fit its type" 4 run-fail ;

\ ---- types: the prefix-notation text of a Y record
\ (seed-read.fs has the table of type names, the kinds and their arities)
\ A type's kind and the text of its first argument type.
: first-field ( c-addr u -- f-addr f-u ) field-next 2>r 2drop 2r> ;
: ty-kind ( t u -- k ) first-field lean-types counted-index 0= if t-float then ;
: ty-arg ( t u -- t' u' ) field-next 2drop ;
\ The text after one whole type.
: ty-skip ( t u -- t' u' ) 2dup ty-kind ty-arity >r ty-arg r> 0 ?do recurse loop ;
\ The types passed raw (not boxed) as a function's own argument or result.
: raw? ( k -- flag ) dup t-bool = over t-char = or swap t-u8 t-usize 1+ within or ;

\ ---- arguments: an item of a list, an array or a pair, split at a comma at depth 0
: trim ( c-addr u -- c-addr' u' )
  begin dup while over c@ bl = while 1 /string repeat then
  begin dup while 2dup + 1- c@ bl = while 1- repeat then ;
: depth+ ( d c -- d' ) dup [char] [ = over [char] ( = or if drop 1+ exit then
  dup [char] ] = swap [char] ) = or if 1- then ;
: comma? ( d c -- flag ) [char] , = swap 0= and ;
\ The index of the first comma at depth 0, or u.
: comma-at ( c-addr u -- k ) {: a u :}
  0 u 0 ?do a i + c@ 2dup comma? if 2drop i unloop exit then depth+ loop drop u ;
\ The text before that comma, and the rest after it.
: item-next ( c-addr u -- rest-addr rest-u item-addr item-u )
  2dup comma-at {: a u k :} a k + u k - dup if 1 /string then a k ;
\ The inside of text that starts with open and ends with the character close, as
\ it is (a String's or a Char's spaces are its own).
: enclosed ( c-addr u o-addr o-u close -- c-addr' u' ) {: a u o ou close :}
  u ou < if bad-arg then a ou o ou compare if bad-arg then
  u ou = if bad-arg then a u + 1- c@ close <> if bad-arg then a ou + u ou - 1- ;
: strip ( c-addr u -- c-addr' u' )
  trim dup if over c@ [char] ( = if s" (" [char] ) enclosed then then ;

: p-other ( c-addr u t tu -- x ) 2drop 2drop s" a type run cannot read" 2 run-fail ;
/types ' p-other xt-table: parsers
\ The value of an argument's text, boxed, by its type's reader.
: parse ( c-addr u t tu -- x ) 2dup ty-kind parsers xt-table@ execute ;
: digits ( c-addr u -- u ) trim field-number 0= if bad-arg then ;
: below ( u max -- u ) over u< if bad-arg then ;
\ A constructor of tag with two fields; Option's some.
: ctor2 ( a b tag -- o ) {: a b tag :}
  tag 2 0 [rt] alloc-ctor dup 0 a [rt] ctor-set dup 1 b [rt] ctor-set ;
: some ( x -- o ) >r 1 1 0 [rt] alloc-ctor dup 0 r> [rt] ctor-set ;
\ A Nat or an Int of any size, made by the runtime from its digits.
: nat-text ( c-addr u -- c-addr u ) trim 2dup decimal-digits? 0= if bad-arg then ;
: p-nat ( c-addr u t tu -- x ) 2drop nat-text [rt] cstr-to-nat ;
: int-text ( c-addr u -- c-addr u ) trim dup if over c@ [char] - = if
  2dup 1 /string nat-text 2drop exit then then nat-text ;
: p-int ( c-addr u t tu -- x ) 2drop int-text [rt] cstr-to-int ;
: p-bool ( c-addr u t tu -- x )
  2drop trim 2dup s" true" compare 0= if 2drop 1 [rt] box exit then
  s" false" compare if bad-arg then 0 [rt] box ;
: text>string ( c-addr u -- s ) 2dup utf8-count [rt] mk-string-unchecked ;
: p-string ( c-addr u t tu -- x ) 2drop trim s\" \"" [char] " enclosed text>string ;
: one-char ( c-addr u -- c )
  2dup utf8-length tuck <> over 0= or if bad-arg then utf8-decode ;
: p-char ( c-addr u t tu -- x ) 2drop trim s" '" [char] ' enclosed one-char [rt] box ;
: p-u8 ( c-addr u t tu -- x ) 2drop digits 255 below [rt] box ;
: p-u16 ( c-addr u t tu -- x ) 2drop digits 65535 below [rt] box ;
: p-u32 ( c-addr u t tu -- x ) 2drop digits 1 32 lshift 1- below [rt] box ;
\ A UInt64 or USize argument: digits of a value below 2^64 (the runtime's Nat compares).
: u64-text ( c-addr u -- u ) nat-text 2dup [rt] cstr-to-nat s" 18446744073709551615"
  [rt] cstr-to-nat [rt] nat-dec-le 0= if bad-arg then decimal>u ;
: p-u64 ( c-addr u t tu -- x ) 2drop u64-text [rt] box-uint64 ;
: p-usize ( c-addr u t tu -- x ) 2drop u64-text [rt] box-usize ;
: p-unit ( c-addr u t tu -- x ) 2drop trim s" ()" compare if bad-arg then 0 [rt] box ;
: p-items ( c-addr u t tu -- list ) {: a u t tu | x :}
  a u trim nip 0= if 0 [rt] box exit then
  a u item-next t tu parse to x t tu recurse x swap 1 ctor2 ;
: p-list ( c-addr u t tu -- x ) ty-arg 2>r trim s" [" [char] ] enclosed 2r> p-items ;
: push-items ( c-addr u t tu arr -- arr ) {: a u t tu arr :}
  a u begin trim dup while item-next t tu parse arr swap [rt] array-push to arr repeat
  2drop arr ;
: p-array ( c-addr u t tu -- x ) ty-arg 2>r trim s" #[" [char] ] enclosed 2r>
  0 [rt] box [rt] mk-empty-array-with-capacity push-items ;
: p-option ( c-addr u t tu -- x )
  ty-arg 2>r trim 2dup s" none" compare 0= if 2drop 2r> 2drop 0 [rt] box exit then
  2dup s" some " string-prefix? 0= if bad-arg then 5 /string strip 2r> parse some ;
: p-prod ( c-addr u t tu -- x ) {: a u t tu | x :}
  a u strip item-next t tu ty-arg parse to x t tu ty-arg ty-skip parse x swap 0 ctor2 ;
' p-nat t-nat parsers xt-table!          ' p-int t-int parsers xt-table!
' p-bool t-bool parsers xt-table!        ' p-string t-string parsers xt-table!
' p-char t-char parsers xt-table!        ' p-u8 t-u8 parsers xt-table!
' p-u16 t-u16 parsers xt-table!          ' p-u32 t-u32 parsers xt-table!
' p-u64 t-u64 parsers xt-table!          ' p-usize t-usize parsers xt-table!
' p-unit t-unit parsers xt-table!        ' p-list t-list parsers xt-table!
' p-array t-array parsers xt-table!      ' p-option t-option parsers xt-table!
' p-prod t-prod parsers xt-table!
\ A boxed value as a function takes or gives it, and back.
: unboxed ( x k -- x' ) dup t-u64 = if drop [rt] unbox-uint64 exit then
  dup t-usize = if drop [rt] unbox-usize exit then raw? if [rt] unbox then ;
: boxed ( x k -- x' ) dup t-u64 = if drop [rt] box-uint64 exit then
  dup t-usize = if drop [rt] box-usize exit then raw? if [rt] box then ;
\ A function's own argument: a String is its text, unquoted.
: argument ( c-addr u t tu -- x )
  2dup ty-kind dup t-string = if drop 2drop text>string exit then >r parse r> unboxed ;

\ ---- printing, as Lean's Repr at precedence prec (0, or true: an argument)
: s-other ( x t tu prec -- ) 2drop 2drop s" a type run cannot print" 2 run-fail ;
/types ' s-other xt-table: showers
\ Print a boxed value of a type.
: show ( x t tu prec -- ) >r 2dup ty-kind showers xt-table@ r> swap execute ;
: .u ( u -- ) 0 <# #s #> type ;
\ A result that is an object of the kind its type needs, else a malformed
\ seed's (status 2, never read as that kind).
: not-its-type ( -- ) s" a value not of its type" 2 run-fail ;
: object-of ( x tag -- x )
  over [rt] scalar? if not-its-type then over [rt] ptr-tag <> if not-its-type then ;
: number-of ( x -- x ) dup [rt] scalar? 0= if [rt] tag-mpz object-of then ;
: s-nat ( x t tu prec -- ) 2drop drop number-of [rt] nat>decimal type ;
: .hex2 ( c -- ) pad hex-byte! pad 2 type ;
: escape? ( c q -- flag ) over = swap dup [char] " = swap [char] \ = or or ;
: control? ( c -- flag ) dup bl < swap 127 = or ;
: escaped ( c q -- )
  over swap escape? if [char] \ emit emit exit then
  dup 10 = if drop ." \n" exit then dup 9 = if drop ." \t" exit then
  dup control? if ." \x" .hex2 exit then emit ;
: .quoted ( c-addr u q -- ) {: q :} q emit bounds ?do i c@ q escaped loop q emit ;
: s-string ( x t tu prec -- )
  2drop drop [rt] tag-string object-of
  dup [rt] string-cstr swap [rt] string-size 1- [char] " .quoted ;
: s-char ( x t tu prec -- ) 2drop drop [rt] unbox pad utf8-put pad swap [char] ' .quoted ;
\ A negative Int as an argument in parentheses, as Lean's Repr puts it.
: s-int ( x t tu prec -- ) >r 2drop number-of [rt] int>decimal over c@ [char] - = r> and
  if ." (" type ." )" else type then ;
: s-bool ( x t tu prec -- ) 2drop drop [rt] unbox if ." true" else ." false" then ;
: s-uint ( x t tu prec -- ) 2drop drop [rt] unbox .u ;
: s-u64 ( x t tu prec -- ) 2drop drop [rt] unbox-uint64 .u ;
: s-usize ( x t tu prec -- ) 2drop drop [rt] unbox-usize .u ;
: s-unit ( x t tu prec -- ) 2drop 2drop ." ()" ;
: comma ( n -- ) if ." , " then ;
: s-items ( list et etu -- ) {: x et etu :} 0 x begin dup [rt] obj-tag while
  over comma dup 0 [rt] ctor-get et etu 0 show 1 [rt] ctor-get swap 1+ swap repeat 2drop ;
: s-list ( x t tu prec -- ) drop ty-arg ." [" s-items ." ]" ;
: s-element ( arr i et etu -- ) 2>r [rt] box [rt] array-fget dup 2r> 0 show [rt] dec ;
: s-array ( x t tu prec -- ) drop ty-arg {: x et etu :} x [rt] tag-array object-of {: a :}
  ." #[" a [rt] array-get-size [rt] unbox 0 ?do i comma a i et etu s-element loop ." ]" ;
: s-option ( x t tu prec -- ) {: x t tu prec :} x [rt] obj-tag 0= if ." none" exit then
  prec if ." (" then ." some " x 0 [rt] ctor-get t tu ty-arg true show
  prec if ." )" then ;
\ A pair's fields; a pair whose second type is a pair again goes on, as (a, b, c).
: s-fields ( x t tu -- ) ty-arg {: x at atu :} x 0 [rt] ctor-get at atu 0 show ." , "
  x 1 [rt] ctor-get at atu ty-skip 2dup ty-kind t-prod = if recurse exit then 0 show ;
: s-prod ( x t tu prec -- ) drop ." (" s-fields ." )" ;
' s-nat t-nat showers xt-table!          ' s-int t-int showers xt-table!
' s-bool t-bool showers xt-table!        ' s-string t-string showers xt-table!
' s-char t-char showers xt-table!        ' s-uint t-u8 showers xt-table!
' s-uint t-u16 showers xt-table!         ' s-uint t-u32 showers xt-table!
' s-u64 t-u64 showers xt-table!          ' s-usize t-usize showers xt-table!
' s-unit t-unit showers xt-table!        ' s-list t-list showers xt-table!
' s-array t-array showers xt-table!      ' s-option t-option showers xt-table!
' s-prod t-prod showers xt-table!

\ ---- the command line
begin-structure /run
  field: rn-ld  field: rn-init  field: rn-stats  field: rn-seeds  field: rn-missing
  field: rn-trace
end-structure
: usage ( -- )
  ." usage: run [--lean-path DIR] [--seed FILE]... [--no-init] [--stats] [--missing]"
  ."  [--verbose] [--keep-going] [--trace-stop]" cr
  s"   NAME ARG..." 4 run-fail ;
\ The next argument; an empty one is an argument (an empty String), only the end
\ of the command line has no address.
: command-arg ( -- c-addr u ) next-arg over 0= if usage then ;
\ A name declared twice: a seed of a Lean file (dump_ir --file) holds its own copy of each
\ declaration it uses, so it is loaded alone (Lean's environment holds a name once).
: .twice ( info -- ) ." leanforth run: " info-name@ type ."  is declared twice: a seed"
  ."  of a file holds the declarations it uses and loads alone (docs/user/RUN.md)" cr ;
\ The outcomes that blame no line of the seed.
: seed-refused ( outcome -- )
  dup outcome-full = if s" no room for the seed" 3 run-fail then
  outcome-unsupported <> if exit then
  s" a seed must be a file: a pipe cannot be read again" 4 run-fail ;
: seed-failed ( outcome rn -- ) swap seed-refused
  rn-ld @ dup load-twice ?dup if .twice then
  ." leanforth run: a seed file that cannot be read or is malformed, line "
  load-line .u cr 4 stop ;
: load-one ( c-addr u rn -- ) {: rn :}
  false rn rn-ld @ load-seed dup ok? 0= if rn seed-failed then drop
  1 rn rn-seeds +! ;
\ The same with a look at the file's bytes before a record of them is read: xt ( digest --
\ ) gets their SHA-256.
: ?taken ( outcome rn -- ) over ok? if 2drop else seed-failed then ;
: load-looked ( xt c-addr u rn -- ) {: rn :}
  rn rn-ld @ load-text rn ?taken  rn rn-ld @ load-sum swap execute
  rn rn-ld @ load-records rn ?taken  1 rn rn-seeds +! ;
\ The seeds whose names xt ( k -- c-addr u ) gives, by their index c-addr u
\ (load-indexed.fs): why not, and nothing is loaded, or 0.
: load-by-index ( xt c-addr u rn -- why | 0 )
  {: rn :}  rn rn-ld @ load-indexed dup ok? 0= if rn seed-failed then drop
  dup 0= if seeds# rn rn-seeds +! then ;
\ Every seed compiled: the modules initialised in their order (unless --no-init:
\ then load-bind alone) and the option of Lean's C++ registered, then the end of
\ initialisation marked, as Lean's main does before running (load-init refuses only a
\ sealed program, which loads no
\ seed: nothing is pending then).
\ A report on every body, or their names on a return path: all compiled first.
: all-bodies? ( rn -- flag ) dup rn-stats @
  over rn-missing @ or over rn-trace @ or swap rn-init @ 0= or ;
: initialise ( rn -- )  dup all-bodies? if dup rn-ld @ load-all then
  dup rn-init @ if dup rn-ld @ load-init drop [rt] options-ready
    else load-bind then drop
  [rt] io-mark-end-initialization ;
\ A seed's body that cannot be read (load.fs said which, on standard error): the status of
\ a seed refused when it is loaded, or 3 for one nested too deep or without room.
: body-status ( outcome -- n ) outcome-full = if 3 else 4 then ;
\ A failed initialiser stops the run before NAME (status 5), as Lean's main stops
\ before user code when a module's initialiser returns an error (EmitC's
\ emitDeclInit, emitMainFn): a constant whose initialiser failed holds no value. One that
\ needed a body of the seed that cannot be read has that body's status.
: init-status ( code -- n ) seed-thrown if body-status else drop 5 then ;
: init-stop ( code info -- ) ." leanforth run: the initialisation of " info-name@ type
  ."  failed" cr init-status stop ;
: init-check ( rn -- )
  rn-ld @ dup load-failed ?dup if swap load-failed-code swap init-stop then drop ;
\ --no-init leaves every constant unwritten, so NAME is never run after it (review tr-p3b
\ L8, --keep-going's rule): status 5.
: no-init-stop ( rn -- ) rn-init @ ?exit
  ." leanforth run: --no-init skipped the initialisation; NAME is not run" cr 5 stop ;
\ The options that set a switch of rn.
: switch ( c-addr u rn -- flag ) {: c u rn :}
  c u s" --no-init" compare 0= if false rn rn-init ! true exit then
  c u s" --trace-stop" compare 0= if true rn rn-trace ! true exit then
  c u s" --missing" compare 0= if true rn rn-missing ! true exit then false ;
\ The options that set a switch of rn's loader (--stats one of rn's too).
: loader-switch ( c-addr u rn -- flag ) {: c u rn :} rn rn-ld @ {: ld :}
  c u s" --verbose" compare 0= if ld load-verbose true exit then
  c u s" --keep-going" compare 0= if ld load-keep-going true exit then
  c u s" --stats" compare 0= if true rn rn-stats ! ld load-list-inits true exit then
  c u rn switch ;
: option ( c-addr u rn -- flag ) {: c u rn :}
  c u s" --seed" compare 0= if command-arg rn load-one true exit then
  c u rn loader-switch ;
: .emit ( bodies statements slots cf -- ) {: b s f c :} ." bodies " b .u
  ."  statements " s .u ."  largest frame " f .u ."  control-flow depth " c .u cr ;
: .missing ( uses c-addr u -- ) ." missing " type space .u cr ;
: .binds ( ld -- ) dup load-bound ." exports bound as runtime words " .u cr
  load-shadowed ." exports shadowed by runtime words " .u cr ;
: .stats ( rn -- ) dup rn-missing @ if ['] .missing rt-missing-each then
  dup rn-stats @ 0= if drop exit then rn-ld @ dup load-emitter emit-stats .emit
  dup load-inits ." initialised " swap .u ."  failed " .u cr .binds
  rt-missing ." runtime words missing " swap .u ."  uses " .u cr ;
\ NAME's record, and the types of its signature after their count.
: info-of ( c-addr u -- info ) 2dup info-find ?dup if nip nip exit then
  ." leanforth run: no declaration " type cr 4 stop ;
: sig-of ( info -- sig-addr sig-u ) info-sig @ dup 0= if
  drop s" the declaration has no signature run reads" 2 run-fail then cell-count ty-arg ;
: callable? ( info -- xt ) made dup info-kind @ info-function = if info-xt @ exit then
  dup info-kind @ info-constant = if drop 0 exit then
  drop s" the declaration did not compile" 5 run-fail ;
\ An argument of a type from the command line: none for an erased type.
: one-arg ( t tu -- x ) 2dup ty-kind t-type = if 2drop 0 [rt] box exit then
  2>r command-arg 2r> argument ;
\ The arguments, one for each type before the result; the result's type.
: arguments ( sig-addr sig-u -- i*x t tu )
  2dup ty-skip dup 0= if 2drop exit then 2>r one-arg 2r> recurse ;
: call ( info -- x ) dup callable? ?dup if nip execute exit then constant-value ;
\ The call, the data stack checked: one result in place of the arguments,
\ at depth d (a body that leaves another count stops the run, status 5).
: checked-call ( i*x info d -- x )
  >r call depth r> <> if s" the function left the data stack unbalanced" 5 run-fail then ;
: result ( x t tu -- ) {: x t tu :} x t tu ty-kind boxed t tu 0 show cr ;
\ The compiled program sealed (decls.fs), then NAME run on its arguments, the tasks still
\ queued run (lean_finalize_task_manager, which Lean's main calls before it shows the
\ result), and the result printed.
: run-name ( c-addr u -- ) lean-code-seal info-of depth {: info d :} info sig-of arguments
  2>r info d checked-call [rt] finalize-task-manager 2r> result ;
\ --trace-stop: the compiled Lean functions (words of lean-code) that Gforth's stored
\ backtrace names at the run's first THROW: each return address names the word called
\ there, so a function called directly is named, one entered by EXECUTE (NAME itself, a
\ closure's or a task's function) is not, its own callees are. While NAME runs, Gforth's
\ store-backtrace keeps the first THROW's (the deepest), which a CATCH that throws again
\ (lib/bounds.fs's finally, around each task's run) would otherwise replace. A task that
\ throws on stacks of its own (lib/area.fs) stores it there: it is copied to the main
\ program's, and names what that task was in, not what waits for it.
[defined] stored-backtrace [defined] >bt-entry and [if]
action-of store-backtrace constant gforth-store-backtrace
stored-backtrace constant run-backtrace   \ the main program's, which loads this file
\ store-backtrace while NAME runs: only the first THROW's is stored.
: store-first ( -- ) run-backtrace $@len if exit then  gforth-store-backtrace execute
  stored-backtrace run-backtrace <> if stored-backtrace $@ run-backtrace $! then ;
: keep-first-backtrace ( -- )
  stored-backtrace $free ['] store-first is store-backtrace nothrow ;
: lean-word? ( nt -- flag ) dup name>string lean-code search-wordlist
  if swap name>interpret = exit then drop false ;
: .lean-entry ( ret -- ) >bt-entry ?dup if dup lean-word? if id. cr exit then drop then ;
: .lean-path ( -- ) ." leanforth run: the Lean declarations on the return path:" cr
  stored-backtrace $@ bounds ?do i @ .lean-entry cell +loop ;
: traced ( c-addr u -- ) keep-first-backtrace ['] run-name catch
  gforth-store-backtrace is store-backtrace ?dup if nip nip .lean-path throw then ;
[else]
\ A Forth without Gforth 1.0's backtrace (review tr-p3c L2): the run, and the stop said.
: .lean-path ( -- ) ." leanforth run: --trace-stop needs Gforth 1.0's backtrace" cr ;
: traced ( c-addr u -- ) ['] run-name catch ?dup if nip nip .lean-path throw then ;
[then]
: name-run ( c-addr u rn -- ) rn-trace @ if traced exit then run-name ;
: new-run ( -- rn ) /run allocate throw dup /run erase true over rn-init !
  100000000 load-new ok? 0= if s" no room for the loader" 3 run-fail then over rn-ld ! ;
\ The run made ready: initialised, then the task manager started (tasks.fs), as Lean's
\ main starts it once the initialisers succeeded (EmitC's emitMainFn).
: ready ( rn -- ) dup initialise dup .stats init-check [rt] init-task-manager ;
: run-cli ( -- ) new-run {: rn :}
  begin next-arg over while 2dup s" --" string-prefix?
  while rn option 0= if usage then repeat rn ready rn no-init-stop rn name-run exit then
  2drop rn ready rn rn-stats @ rn rn-missing @ or ?exit
  rn rn-seeds @ 0= if usage then ;
: run-status ( code -- n true | code false )   \ a run-fail's own
  run-throw-base over - dup 1 6 within if nip true else drop false then ;
\ The exit status of a THROW code: a run-fail's own; else 5, after Lean's text of an
\ exception of its interpreter that nothing caught, or the code.
: status ( code -- n )
  dup [rt] rt-exception = if [rt] caught-text show-uncaught 5 exit then
  dup ir-refused-throw = if drop 5 exit then   \ its reason is on standard error
  seed-thrown if body-status exit then  run-status if exit then
  ." leanforth run: the run stopped with THROW " . cr 5 ;
lf-il set-current
\ The command: run the command line (next-arg's arguments); the exit status
\ (0 to 5), which the launcher leaves Gforth with, plus 100.
: il-run ( -- n ) ['] run-cli catch ?dup if status else 0 then ;
module-close
base !   \ the BASE this file was loaded with
