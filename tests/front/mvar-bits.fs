\ Unit tests of the front end's reads of the data word (ADR 0022; hasmvar
\ slice A2) and of the walks that skip on it, by the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md: core/terms.fs's readers and
\ meta-spine.fs's lf-meta-has-fvar? on terms that hold a metavariable
\ (each fact of the word, as for any node); term-find.fs's skipping walk
\ (a node skipped is neither tested nor entered; its heap refused: full);
\ hasAssignableMVar, Level.hasMVar of a level and of a leaf, reduce-nat's
\ hasMVar || hasFVar; instantiateMVars (a term with no metavariable is
\ itself, a Sort whose level metavariable is assigned is rebuilt, an
\ assigned metavariable after a first part that holds none, which has no
\ spine cells, is replaced); elimMVarDeps through mkLambdaFVars;
\ instantiate1, abstract and instantiateLevelParams on terms that hold a
\ metavariable (each the same term as a walk into the node gave);
\ Expr.hasMVar as one read (a walk only without a word). Then
\ every record of the store after these runs: its word worked out again
\ from its fields (tests/support/expr-data-sweep.fs), and its three
\ occurrence bits a full walk's answers. Every T{ }T checks the data
\ stack's depth. Nothing here checks or accepts a theorem.
include ../support/tester.fs
include ../support/heap-watch.fs
require ../../src/load/front.fs
require ../support/expr-data-sweep.fs

lf-author-begin lf-mctx-reset lf-lctx-reset 100000 lf-term-capacity! drop
: made ( x outcome -- x ) ok? 0= abort" mvar-bits: not made" ;
: app ( f a -- t ) lf-mk-app ;
: lam ( type body -- t ) lf-term-lam lf-made! ;
: lsucc ( level -- level' ) lf-level-succ lf-made! ;
: lmax ( a b -- level ) lf-level-max lf-made! ;
: sort ( level -- t ) dup lf-level-identity drop lf-hterm-sort lf-made! drop ;
: annot ( child key -- t ) lf-annot made ;

\ A symbolic Sort (a concrete one, 0 lf-term-sort, has no data word).
0 sort constant prop
: hole ( -- m ) prop mv-natural lf-mvar-new made ;
0 lf-term-bvar drop constant b0
1 lf-term-bvar drop constant b1
prop lf-lctx-local made constant x
0 s" u" lf-name-str drop constant u-name
u-name lf-level-param lf-made! constant u
lf-level-mvar-new made constant ?l
s" Nat" 0 lf-mk-const constant nat
hole constant m
nat x app constant nx

\ ---- 1. The word of a node above a metavariable keeps its other facts.
T{ x m app lf-meta-has-fvar? m nat app lf-meta-has-fvar? x lf-meta-has-fvar? nat lf-meta-has-fvar?
   -> true false true false }T
T{ m b1 app lf-term-loose m b1 app lf-meta-loose -> 2 true 2 outcome-ok }T
T{ m nat app lf-term-fvar-mvar-free? ?l sort nat app lf-term-fvar-mvar-free? -> false true }T

\ ---- 2. term-find.fs's skipping walk: a skipped node is neither tested
\ nor entered (its image 0), the root too.
: fvar? ( x leaf -- x flag ) lf-term-tag@ lf-tag-fvar = ;
: never ( node -- flag ) drop false ;
: always ( node -- flag ) drop true ;
: any ( leaf -- flag ) drop true ;
T{ nx 0 ' fvar? ' never lf-term-holds-skip-with? nx 0 ' fvar? ' always lf-term-holds-skip-with?
   -> true outcome-ok false outcome-ok }T
T{ nx 0 ' fvar? ' lf-term-fvar-mvar-free? lf-term-holds-skip-with?
   nat nat app 0 ' fvar? ' lf-term-fvar-mvar-free? lf-term-holds-skip-with?
   -> true outcome-ok false outcome-ok }T
T{ nat nat app ' any ' lf-term-mvar-free? lf-term-holds-skip?
   m nat app ' any ' lf-term-mvar-free? lf-term-holds-skip? -> false outcome-ok true outcome-ok }T
\ Its heap blocks refused: full, as every walk of dag-walk.fs.
T{ 1 heap-refusals ! m nat app ' lf-mvar? ' lf-term-mvar-free? lf-term-holds-skip?
   0 heap-refusals ! nip -> outcome-full }T

\ ---- 3. hasAssignableMVar (an unassigned metavariable of the current
\ depth, term or level), skipping what holds none, the root first.
T{ hole lf-meta-has-assignable? nx lf-meta-has-assignable? m nat app lf-meta-has-assignable?
   -> true false true }T
T{ lf-level-mvar-new made sort nat app lf-meta-has-assignable? -> true }T

\ ---- 4. Level.hasMVar: a level's bit; the level walk for a level that is
\ not allocated. A leaf's (a Sort's level, a constant's universe
\ arguments), and reduce-nat's hasMVar || hasFVar, which reads the level
\ bit of a term that is not open.
T{ ?l lf-level-has-mvar? u lf-level-has-mvar? u ?l lmax lsucc lf-level-has-mvar?
   -> true outcome-ok false outcome-ok true outcome-ok }T
T{ lf-level-count @ 9 + lf-level-has-mvar? nip ok? -> false }T
T{ ?l sort lf-leaf-level-mvar? nat lf-leaf-level-mvar? m lf-leaf-level-mvar?
   -> true outcome-ok false outcome-ok false outcome-ok }T
T{ s" List" ?l 1 lf-mk-const lf-leaf-level-mvar? s" List" u 1 lf-mk-const lf-leaf-level-mvar?
   -> true outcome-ok false outcome-ok }T
T{ nat nat app lf-meta-has-mvar-fvar? ?l sort nat app lf-meta-has-mvar-fvar? nx lf-meta-has-mvar-fvar?
   -> false outcome-ok true outcome-ok true outcome-ok }T

\ ---- 5. instantiateMVars: a term with no metavariable is itself; a Sort
\ whose level metavariable is assigned is rebuilt (the level bit, not
\ only the term one); an assigned metavariable after a first part that
\ holds none (skipped, so with no spine cells) is replaced, the skipped
\ part kept as it is; an assigned head applied to a skipped argument.
lf-level-mvar-new made constant ?k
T{ ?k u lf-level-mvar-assign -> outcome-ok }T
: same ( t -- flag outcome ) dup lf-instantiate-mvars >r = r> ;
T{ nx same prop same -> true outcome-ok true outcome-ok }T
T{ ?k sort lf-instantiate-mvars swap lf-term-first@ u = -> outcome-ok true }T
\ An assigned level metavariable keeps its bit: its leaf is not skipped.
T{ ?k sort lf-leaf-level-mvar? ?k sort lf-term-level-mvar-free? -> true outcome-ok false }T
hole constant nh
T{ nh nat lf-mvar-assign -> outcome-ok }T
T{ nx nh app lf-instantiate-mvars swap dup lf-term-first@ nx = swap lf-term-second@ nat =
   -> outcome-ok true true }T
T{ nx nh app b0 app lf-instantiate-mvars swap lf-term-first@ dup lf-term-first@ nx =
   swap lf-term-second@ nat = -> outcome-ok true true }T
hole constant f
T{ f prop b0 lam lf-mvar-assign -> outcome-ok }T
T{ f nx app lf-instantiate-mvars swap nx = -> outcome-ok true }T
\ The skipped first part's cells are never read, whatever the block
\ holds: the spine block poisoned first, every node's head cell f (whose
\ value takes one argument, an image the walk makes) and count cell 0,
\ and handed to mv-spine-block (heap-watch.fs's heap-keep: the next
\ block of its size is this one); nat x ?f is still nat x applied to
\ ?f's value, not a beta step of ?f's value over the skipped part's
\ arguments.
: poison ( addr u -- ) 2 cells / 0 ?do f over ! 0 over cell+ ! 2 cells + loop drop ;
: spine-bytes ( -- u ) lf-term-mark 2* cells 1 max ;
: poisoned ( -- ) spine-bytes dup allocate throw swap 2dup poison over swap heap-keep free throw ;
nx f app constant nxf
T{ poisoned nxf lf-instantiate-mvars swap dup lf-term-first@ nx = swap lf-term-second@ f lf-mvar-value drop =
   -> outcome-ok true true }T
T{ heap-again @ heap-kept @ -> 0 0 }T
\ An assigned metavariable keeps its bit (Lean's: "mentions one").
T{ nh lf-term-has-mvar? nh lf-term-mvar-free? -> true false }T

\ ---- 6. elimMVarDeps (telescope.fs's tl-offender skips what holds no
\ term metavariable): fun z => ?q z, ?q made in z's scope, reverts ?q,
\ which is then assigned; fun z => z, with none, is built at once.
variable q-cell
: q-body ( fvar -- e ) hole dup q-cell ! swap app ;
: z-body ( fvar -- e ) ;
: lam-of ( xt -- lam ) prop s" z" lfa-intern lf-binder-default lf-lambda-local ;
: lam-q ( -- lam ) ['] q-body lam-of ;
: lam-z ( -- lam ) ['] z-body lam-of ;
T{ ' lam-q lf-with-new-locals lf-term-lam? q-cell @ lf-mvar-value nip -> true true }T
T{ ' lam-z lf-with-new-locals dup lf-term-lam? swap lf-term-second@ 0 lf-term-bvar-is? -> true true }T

\ ---- 7. instantiate1, abstract and instantiateLevelParams over a node
\ that holds a metavariable: kept when its word shows nothing to change,
\ rebuilt where it does.
: kept? ( t t' outcome -- flag outcome ) >r = r> ;
T{ nx m app dup nat lf-meta-instantiate1 kept? -> true outcome-ok }T
T{ m b0 app nat lf-meta-instantiate1 swap lf-term-second@ nat = -> outcome-ok true }T
create xs x ,
T{ m nat app dup xs 1 lf-meta-abstract kept? ?l sort nat app dup xs 1 lf-meta-abstract kept?
   -> true outcome-ok true outcome-ok }T
T{ x m app xs 1 lf-meta-abstract swap lf-term-first@ 0 lf-term-bvar-is? -> outcome-ok true }T
\ A metavariable abstracted (mkLambdaFVars over one): a node with no free
\ variable is entered for it.
create m-cell m ,
T{ nat m app m-cell 1 lf-meta-abstract swap lf-term-second@ 0 lf-term-bvar-is? -> outcome-ok true }T
create names u-name ,
create levels 0 ,
T{ m nat app dup names levels 1 lf-meta-instantiate-level-params kept? -> true outcome-ok }T
T{ m u sort app names levels 1 lf-meta-instantiate-level-params
   swap lf-term-second@ lf-term-first@ -> outcome-ok 0 }T

\ ---- 8. Expr.hasMVar: one read of the word, either kind, an annotation's
\ child included (Lean's mdata has its child's flag); a term without a
\ word (over a concrete Sort) walked, each leaf by its word: an
\ annotation, a leaf to the walk, by its child's (true over a hole, as
\ Lean's, where the walk's tag test gave false before), a level
\ metavariable's Sort; an annotation over a child without a word is not
\ entered (its hole missed: only a concrete Sort or an unsupported form
\ makes a node without a word, and no front-end word builds one).
0 lf-term-sort drop constant cprop
T{ nx lf-meta-has-mvar? m nat app lf-meta-has-mvar? ?l sort nat app lf-meta-has-mvar?
   -> false outcome-ok true outcome-ok true outcome-ok }T
T{ m lf-annot-match annot lf-meta-has-mvar? nat lf-annot-match annot lf-meta-has-mvar?
   -> true outcome-ok false outcome-ok }T
T{ cprop m lam lf-meta-has-mvar? cprop nat lam lf-meta-has-mvar? cprop lf-meta-has-mvar?
   -> true outcome-ok false outcome-ok false outcome-ok }T
T{ cprop m lf-annot-match annot lam lf-meta-has-mvar? cprop nat lf-annot-match annot lam
   lf-meta-has-mvar? -> true outcome-ok false outcome-ok }T
T{ cprop ?l sort lam lf-meta-has-mvar? cprop ?l sort lf-annot-match annot lam lf-meta-has-mvar?
   -> true outcome-ok true outcome-ok }T
T{ cprop cprop m lam lf-annot-match annot lam lf-meta-has-mvar? -> false outcome-ok }T
\ A term with a word is answered with no walk: no heap block asked for.
T{ 1 heap-refusals ! m nat app lf-meta-has-mvar? nx lf-meta-has-mvar? heap-refusals @
   0 heap-refusals ! -> true outcome-ok false outcome-ok 1 }T
\ meta-spine.fs's lf-meta-mvar-free? (Lean's !hasExprMVar), by the word
\ first: a hole under an annotation is not free (it was, by the
\ annotation's tag, before); a level metavariable is no term one; a node
\ without a word is taken to hold one, but a concrete Sort.
T{ m lf-annot-match annot lf-meta-mvar-free? nat lf-annot-match annot lf-meta-mvar-free?
   m lf-meta-mvar-free? ?l sort lf-meta-mvar-free? -> false true false true }T
T{ cprop nat lam lf-meta-mvar-free? cprop nat lam lf-annot-match annot lf-meta-mvar-free?
   cprop lf-meta-mvar-free? -> false false true }T

\ ---- 9. Every record after these runs: its word worked out again from
\ its fields, and its term-metavariable, level-metavariable and
\ free-variable bits the answers of a full walk (annotations entered, as
\ their word is their child's).
\ (A leaf's level bit from its levels' structure, expr-data-sweep.fs's
\ eds-leaf, not from the bits mvars.fs's leaf test skips on.)
m lf-annot-match annot drop  ?l sort lf-annot-match annot drop
: emv? ( leaf -- flag ) lf-mvar? ;
: lmv? ( leaf -- flag ) eds-leaf lf-data-level-mvar-bit and 0<> ;
: fv? ( leaf -- flag ) lf-term-tag@ lf-tag-fvar = ;
: walked ( t xt -- flag ) lf-term-holds-through? drop ;
: bit-bad? ( t xt bit -- flag ) >r over swap walked swap r> lf-term-word-has? <> ;
: rec-bad? ( t -- flag )
  dup ['] emv? lf-data-expr-mvar-bit bit-bad? over ['] lmv? lf-data-level-mvar-bit bit-bad? or
  swap ['] fv? lf-data-fvar-bit bit-bad? or ;
: known-bad? ( t -- flag ) dup lf-term-data@ if drop rec-bad? else drop false then ;
: walk-sweep ( -- n ) 0 lf-term-count @ 0 ?do i lf-term-base + known-bad? - loop ;
T{ walk-sweep term-data-sweep -> 0 0 }T

T{ depth -> 0 }T
cr .( mvar-bits.fs: all tests passed) cr
bye
