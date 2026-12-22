\ Unit test of the bridge's recursion past the stacks (review M5: native recursion, as the
\ C++'s): a term deeper than the stacks hold ends each walk with Gforth's stack overflow
\ THROW (-3 the data stack, -5 the return stack, locals-full the locals stack, whichever fills
\ first: the Makefile runs this file with Gforth's default data stack and again with
\ -d 16M, where the return stack of scripts/gforth-options, 1 MiB, or the default locals
\ stack fills first), and every record the walk allocated (the
\ walk's, the comparison's, instantiateMVars' and their memos) is given back. The partial
\ results on the data stack are not counted objects of the heap's blocks (they leak, which is
\ accepted: the run ends, docs/development/BRIDGE.md "Recursion").
include ../support/heap-watch.fs
include support.fs
lean' BridgeTest.ctx constant 'ctx
: deep ( leaf n -- e ) 0 ?do s" F" cst swap app loop ;
100000 constant levels
0 bv levels deep constant in-1   0 bv levels deep constant in-2   s" x" fv constant in-x
s" a" mv levels deep constant in-m   1 box 'ctx execute constant ctx1
\ The host's code for a full locals stack, asked of it: -2058 on Gforth 1.0, -9 on 0.7.3.
: sink ( a b c d -- ) {: a b c d :} a b c d recurse a b c d 2drop 2drop ;
: sunk ( -- code ) 1 2 3 4 ['] sink catch >r 2drop 2drop r> ;
sunk constant locals-full
T{ locals-full -2058 = locals-full -9 = or -> true }T
: overflow? ( code -- flag ) dup -3 = over -5 = or swap locals-full = or ;
\ The THROW code of xt and the blocks it left allocated.
: deep-run ( xt -- code blocks ) live-blocks @ >r catch live-blocks @ r> - ;
: inst ( -- ) in-1 in-x expr-instantiate1 dec ;
: loose ( -- ) in-1 0 box expr-has-loose-bvar drop ;
: eqv ( -- ) in-1 in-2 expr-eqv drop ;
: lifted ( -- ) in-1 0 box 1 box expr-lift-loose-bvars dec ;
: mvars ( -- ) ctx1 dup inc in-m dup inc instantiate-expr-mvars dec ;
T{ ' inst deep-run swap overflow? -> 0 true }T
T{ ' loose deep-run swap overflow? -> 0 true }T
T{ ' eqv deep-run swap overflow? -> 0 true }T
T{ ' lifted deep-run swap overflow? -> 0 true }T
T{ ' mvars deep-run swap overflow? -> 0 true }T
\ With a data stack of a million cells or more, another stack fills first: the return
\ stack for instantiate's walk, the locals stack for instantiateMVars' (its words keep
\ their arguments in locals).
: big-data? ( -- flag ) s" STACK-CELLS" env-cells 1000000 > ;
: codes ( -- c1 c2 )
  big-data? 0= if -5 locals-full exit then ['] inst deep-run drop ['] mvars deep-run drop ;
T{ codes -> -5 locals-full }T
bye
