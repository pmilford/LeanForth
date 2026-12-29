\ Portability adapter: Forth-2012 definitions of the few words the project
\ uses that are not in the Forth-2012 core word set (-ROT, BOUNDS, .S,
\ NDROP, 3DUP, SIGNUM ...), its locals notation, quotations, the standard
\ structure words and standard streams, and env-cells, an environment query
\ of a stack size. Each host word is compiled only when the host lacks it;
\ under Gforth 1.0 this file defines only max-n, ndrop, 3dup, 3drop, signum,
\ env-cells and a CATCH without a fault of Gforth's (TOUPPER, a Gforth word, is
\ defined on a host that lacks it).
\ No state, no dependencies but the streams' (below).
\ Host assumption: cells are two's complement and arithmetic wraps, as on
\ every current host (Forth-2012 itself does not require it). upto? and
\ max-n rely on this. tests/lib/lib.fs checks each one-line fallback
\ against the host's own word.
\ Example: words a Forth-2012 host may lack, the same everywhere.
\   1 2 3 -rot . . .  5 3 >= .  max-n 0> .  7 8 9 2 ndrop .  s" no-such" env-cells .
\   \ prints: 2 1 3 -1 -1 7 0

\ Forth-2012 locals, {: a b | c -- d :}, on Gforth 0.7.3, whose own notation is
\ { a b -- d }: it reads the names with the vocabulary LOCALS-TYPES first in the
\ search order, each leaving what compiles it (a cell and an execution token), and
\ } or -- executes those, the last first. So :} there does what } does. That host
\ has no | (it took one as a name): here | reads the names after it itself, up to
\ the list's end on the same line, and has a literal 0 compiled before each, which
\ the name then takes as its value.
[undefined] {: [if]
: zero-literal ( -- ) 0 postpone literal ;
: names-end? ( c-addr u -- flag )
  dup 0= abort" locals: the names after | end on its line, with -- or :}"
  2dup s" :}" compare if s" --" compare 0= else 2drop true then ;
: {: ( -- i*x ) postpone { ; immediate
  get-current also locals-types definitions
  \ LOCALS-TYPES alone is asked: a program may have a word | of its own.
  s" |" get-current search-wordlist 0= [if]
: :} ( i*x -- ) } ;
: | ( i*x "names" -- )
  begin parse-name 2dup names-end? 0= while evaluate ['] zero-literal repeat
  s" --" compare 0= if [char] } parse 2drop then } ;
  [else] drop [then]
  previous set-current
[then]

\ Quotations, [: ... ;] inside a definition only, on Gforth 0.7.3, which has none:
\ a branch over an unnamed definition whose execution token follows as a literal.
\ :NONAME forgets the definition around it, so [: leaves its last word and the word
\ list of its locals for ;] and has the body write names of locals and open LEAVEs
\ after the outer ones; THEN brings back the outer locals in use. FINISH-CODE: no
\ primitive may be joined with one across the body's start. The body does not see
\ the locals around it.
[undefined] [: [defined] lastcfa and [if]
: [: ( compilation: -- outer orig xt colon-sys )
  locals-wordlist last @ lastcfa @ postpone ahead finish-code
  leave-sp @ locals-dp @ {: leaves names :}
  :noname leaves leave-sp ! names locals-dp ! ; immediate restrict
: ;] ( compilation: outer orig xt colon-sys -- ; run-time: -- xt )
  postpone ; ] {: xt :} postpone then lastcfa ! last ! to locals-wordlist
  xt postpone literal ; immediate restrict
[then]

\ Comparisons and stack words that Gforth provides as extensions.
base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
[undefined] >= [if] : >= ( n1 n2 -- flag ) < 0= ; [then]
[undefined] <= [if] : <= ( n1 n2 -- flag ) > 0= ; [then]
[undefined] u<= [if] : u<= ( u1 u2 -- flag ) u> 0= ; [then]
[undefined] 0<= [if] : 0<= ( n -- flag ) 0> 0= ; [then]
[undefined] 0>= [if] : 0>= ( n -- flag ) 0< 0= ; [then]
[undefined] -rot [if] : -rot ( x1 x2 x3 -- x3 x1 x2 ) rot rot ; [then]
[undefined] toupper [if]
: toupper ( c -- c' ) dup [char] a [char] z 1+ within bl and - ; [then]
\ Three cells copied, or dropped: common extensions that neither Gforth has.
[undefined] 3dup [if]
  : 3dup ( x1 x2 x3 -- x1 x2 x3 x1 x2 x3 ) {: x1 x2 x3 :} x1 x2 x3 x1 x2 x3 ; [then]
[undefined] 3drop [if] : 3drop ( x1 x2 x3 -- ) 2drop drop ; [then]
\ The n cells below n dropped, n >= 0 (a negative n is a fault of the
\ caller's): a common extension, not Forth-2012; Gforth has none.
[undefined] ndrop [if] : ndrop ( xn .. x1 n -- ) 0 ?do drop loop ; [then]
\ -1, 0 or 1 as n is negative, 0 or positive: a common extension Gforth lacks
\ (bigint.fs's signs and the kernel bridge's level order, src/bridge/level.fs).
[undefined] signum [if] : signum ( n -- -1|0|1 ) dup 0< swap 0> - ; [then]
\ A range for ?DO: the end and the start of u address units from addr.
[undefined] bounds [if] : bounds ( addr u -- addr+u addr ) over + swap ; [then]
\ A word that does nothing, for a table or hook that needs an execution
\ token (front/simp-data.fs's elab-put conversion; plan z12 (f)).
[undefined] noop [if] : noop ( -- ) ; [then]
\ The execution token of a name token (Forth-2012 TOOLS EXT): Gforth 0.7.3's name>int.
[undefined] name>interpret [if]
: name>interpret ( nt -- xt ) name>int ; [then]
\ TRAVERSE-WORDLIST (Forth-2012 TOOLS EXT): xt ( i*x nt -- j*x flag ) for each name of wid
\ until flag is false. On Gforth 0.7.3 a word list is a chain of names from WORDLIST-ID,
\ each name's first cell pointing to the one before.
[undefined] traverse-wordlist [if]
: traverse-wordlist ( i*x xt wid -- j*x ) wordlist-id @ {: xt nt :}
  begin nt while nt xt execute 0= if exit then nt @ to nt repeat ; [then]

\ CATCH near the end of the return stack: Gforth's own (0.7.3 and 1.0) needs six cells for
\ its frame, and where fewer are left it never returns: it notes the frame before it is
\ written, and the THROW for the full stack looks for it there, again and again
\ (found in December 2026). Here twelve cells are written first, so that a full stack is
\ an ordinary THROW (-5 or -9) to the CATCH before. Every file that loads this one has
\ this CATCH, on every host.
: returns-tried ( n -- )   \ n cells of the return stack are written, by n calls
  dup if dup 1- recurse then drop ;
[defined] warnings [if] warnings @ warnings off [then]   \ (on purpose the host's name)
: catch ( i*x xt -- j*x 0 | i*x n ) 12 returns-tried catch ;
[defined] warnings [if] warnings ! [then]

\ The standard output and error streams' file ids, which both Gforths
\ name and Forth-2012 does not: elsewhere the POSIX device files, opened
\ when this file loads (a host without them stops here with a THROW).
\ FLUSH-FILE is of the optional File-Access extension: a host without it
\ is taken to write through, with nothing left to flush.
[undefined] stdout [if] s" /dev/stdout" w/o open-file throw constant stdout [then]
[undefined] stderr [if] s" /dev/stderr" w/o open-file throw constant stderr [then]
\ printed-text ( i*x xt -- j*x c-addr u ): what xt prints, as a text; a host that cannot
\ keep it (Gforth 0.7.3) aborts.
[defined] >string-execute [if]
  : printed-text ( i*x xt -- j*x c-addr u ) >string-execute ;
[else]
  : printed-text ( xt -- ) drop true abort" this Forth cannot keep a word's output" ;
[then]
[undefined] flush-file [if] : flush-file ( fileid -- ior ) drop 0 ; [then]

\ SYNONYM (Forth-2012 TOOLS EXT; Gforth 1.0 has it, 0.7.3 not): where the
\ host lacks it, new becomes a colon definition that calls old, which is
\ right for ordinary words only: never name an immediate or parsing word
\ (new would not be immediate). The fallback cannot refuse one: telling
\ an immediate word apart needs FIND, a name lookup that src/lib may not
\ use (tests/core/check_log_isolation.py, N7). Its one use is
\ src/lib/u32.fs's synonym u32@ l@ and u32! l!, ordinary words.
[undefined] synonym [if]
: synonym ( "new" "old" -- ) : ' compile, postpone ; ;
[then]

\ .S, of the optional Programming-Tools word set, which the program words
\ (src/program/verify-semantics.fs) give verification semantics: the depth
\ in angle brackets, then the top nine cells at most, deepest first, each
\ as . prints it, as both Gforths print them (tests/program/verify_ir02.py
\ compares this text with the host's own .S).
[undefined] .s [if]
: .s ( -- ) ." <" depth 0 .r ." > " depth 9 min dup 0 ?do dup i - pick . loop drop ;
[then]

\ Largest positive cell value, and the size of a cell in address units
\ (Gforth 0.7.3 and 1.0 define cell; Forth-2012 does not).
[undefined] max-n [if] -1 1 rshift constant max-n [then]
[undefined] cell [if] 1 cells constant cell [then]

\ The host's answer to an environment query of a cell count (Forth-2012's
\ s" STACK-CELLS" and s" RETURN-STACK-CELLS"), 0 when it gives none: the
\ stacks Gforth was started with, for a module that sizes a recursion by
\ them (front/ac-lt.fs) or a pool that sizes its workers' (task.fs). Not a
\ host word, so it is defined on every host.
: env-cells ( c-addr u -- n ) environment? 0= if 0 then ;

\ Forth-2012 structures (FACILITY EXT), from the standard's reference code;
\ each guarded separately, so a host with only some of them keeps its own.
[undefined] begin-structure [if]
: begin-structure ( "name" -- addr 0 ) create here 0 0 , does> @ ; [then]
[undefined] end-structure [if] : end-structure ( addr n -- ) swap ! ; [then]
[undefined] +field [if] : +field ( n1 n2 "name" -- n3 ) create over , + does> @ + ; [then]
[undefined] field: [if] : field: ( n1 "name" -- n2 ) aligned 1 cells +field ; [then]
base !   \ the BASE this file was loaded with
