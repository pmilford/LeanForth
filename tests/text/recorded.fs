\ Unit tests of src/text/recorded.fs: which names of a text Lean has otherwise than its
\ words do; and of src/text/older.fs, which variable Lean had where. Lean's records are
\ made by hand here, by its own layout; that Lean makes such ones is tested with the seeds
\ (tests/elab/text/other-names.lf, bound-names.lf, two-goals.lf).
: import-body ( xt -- a-addr ) >body ;   \ Forth's, before the trees have a >body of their own
include ../support/heap-watch.fs   \ before the words under test, whose ALLOCATEs it counts
include ./trees.fs
include ../bridge/leaks.fs
include ./reading.fs
:noname ( c-addr u -- flag ) s" some" compare 0<> ; is pattern-variable?

\ ---- Lean's objects.
: place-info ( from synthetic? -- info )   \ of a token of one byte
  if dup box swap 1+ box 1 2 1 ctor-n exit then
  0 box over box 0 box 3 pick 1+ box 0 4 0 ctor-n nip ;
: ident-of ( from c-addr u -- stx ) 2>r false place-info 0 box 2r> dotted 0 box 3 4 0 ctor-n ;
: ident-at ( from -- stx ) s" x" ident-of ;
: made-at ( from -- stx ) true place-info 0 box 0 box 0 box 3 4 0 ctor-n ;   \ by a macro
: node-kind ( stx c-addr u -- stx )
  dotted mk-empty-array rot array-push  0 box -rot 1 3 0 ctor-n ;
: node-of ( stx -- stx ) s" null" node-kind ;
: worded ( from c-addr u -- stx ) 2>r ident-at 2r> node-kind ;
: id ( n -- name ) 0 box swap box name-mk-num ;   \ each time another object
: variable# ( n -- expr ) id 1 1 8 ctor-n ;
: fvar ( -- expr ) 0 variable# ;
: const ( c-addr u -- expr ) dotted 0 box 4 2 8 ctor-n ;
: applied ( expr -- expr ) 0 box 5 2 8 ctor-n ;
: noted ( expr -- expr ) 0 box swap 10 2 8 ctor-n ;
: leaves ( array -- parray )   \ one in the tail, the others two nodes deep
  mk-empty-array swap 1 ctor-1 array-push 0 ctor-1
  mk-empty-array swap array-push 0 ctor-1  mk-empty-array 0 2 0 ctor-n ;
: none ( -- parray ) mk-empty-array leaves ;
: one ( x -- array ) mk-empty-array swap array-push ;
: in-tail ( x -- parray ) mk-empty-array 0 ctor-1 swap one 0 2 0 ctor-n ;
\ A local context is an Array of its variables here, and one of metavariables an Array of
\ the goals' contexts, goal i the i-th: local-decl-find and goal-of are Lean's, and seek so.
: empty ( -- lctx ) mk-empty-array ;
: knows ( lctx n c-addr u -- lctx' )   \ variable n, by that name
  2>r >r  0 box r> id 2r> dotted 0 box 0 4 0 ctor-n array-push ;
: sought ( id decl -- id decl | id 0 ) 2dup 1 ctor-get name-eq 0= if drop 0 then ;
:noname ( lctx id -- option )
  swap 2dup ['] sought array-first nip  dup if dup inc option-some else drop 0 box then
  rot dec swap dec ; ' local-decl-find import-body im-xt !
:noname ( mctx goal -- option )
  over swap unbox array-get-core  0 box swap dup inc 0 ctor-2 option-some
  swap dec ; ' goal-of import-body im-xt !
: info-over ( parts stx expr binder? lctx -- tree )   \ with what stands below it
  {: parts stx e binder? lctx :}
  0 box stx 0 ctor-2  lctx 0 box e 0 4 2 ctor-n  binder? 1 and swap 4 cells u8-field!
  1 ctor-1 parts 1 ctor-2 ;
: info-in ( stx expr binder? lctx -- tree ) 2>r 2>r none 2r> 2r> info-over ;
: info-term ( stx expr binder? -- tree ) empty info-in ;
\ A step that begins at from, for goals with these contexts.
: step-of ( parts stx goals -- tree )
  {: parts stx goals :}
  0 box stx 0 ctor-2  goals  0 box goals array-size 0 ?do i box swap list-cons loop
  0 box 0 box 0 5 0 ctor-n 0 ctor-1 parts 1 ctor-2 ;
: step ( from goals -- tree ) none rot s" rcases" worded 2 pick step-of nip ;
: part ( from goals -- tree ) none rot s" null" worded 2 pick step-of nip ;   \ `| refl =>` of a step
: other ( -- tree ) 0 box 0 box 0 ctor-2 0 1 0 ctor-n 0 ctor-1 none 1 ctor-2 ;   \ of a step without a place
: around ( tree -- tree ) 0 box swap 0 ctor-2 ;   \ a context
: below ( tree -- tree ) 0 box 3 ctor-1 swap in-tail 1 ctor-2 ;   \ below a command
: renewal ( new old -- tree )   \ the variable old has the id new from here on
  id swap id  0 box -rot swap 0 3 0 ctor-n  11 ctor-1 none 1 ctor-2 ;
: hole ( -- tree ) 0 box 2 ctor-1 ;
\ A map of one task, in a node below its root, with an empty entry; or of two of one hash.
: awaiting ( tree -- map )
  >r mk-empty-array 2 box array-push 0 box r> task-pure 0 ctor-2 array-push 0 ctor-1
  1 ctor-1 one 0 ctor-1 ;
: of-one-hash ( tree tree -- map )
  swap task-pure one swap task-pure array-push  mk-empty-array swap 1 ctor-2 ;
: awaiting-none ( -- map ) mk-empty-array 0 ctor-1 ;
\ A snapshot tree whose own messages are log, as a task of a command.
: task-of ( log tasks -- task )
  {: log tasks :}
  s" " mk-string log 0 box 0 ctor-2 0 box 0 box 0 4 1 ctor-n tasks 0 ctor-2
  0 box 0 box 0 box 3 roll task-pure 0 4 0 ctor-n ;
: clean ( -- log ) mk-empty-array ;
: wrong ( -- log ) 0 box one ;
: state ( log trees map tasks -- state )
  {: log trees map tasks :}
  0 box log 6 0 do 0 box loop  0 box map trees 0 3 1 ctor-n  0 box tasks 0 11 0 ctor-n ;
: kept ( state -- ) dup command-kept dec ;
: kept-trees ( array -- ) clean swap leaves awaiting-none mk-empty-array state kept ;

\ ---- What is told: the places, the newest first, and how many.
: text ( c-addr u -- ) 0 command-read text-command <> abort" no command" command-text 2drop variables-noted ;
: others ( -- from1 .. fromn n ) 0 [: seen-from @ swap 1+ ;] others-each ;
: fun-x ( -- ) records-new s" def f := Nat explicit: x x x + fun end f" text ;   \ x at 23, 25, 27

\ As the words say it: bound at 23, and a variable at the others.
T{ fun-x  23 ident-at fvar true info-term one  25 ident-at fvar false info-term array-push  27 ident-at fvar false info-term array-push
   kept-trees others -> 0 }T
\ A constant where a name of the text stands or is bound; its arguments and notes are none.
T{ fun-x  23 ident-at fvar true info-term one  25 ident-at s" x" const false info-term array-push kept-trees others -> 25 1 }T
T{ fun-x  23 ident-at s" x" const applied noted applied false info-term one kept-trees others -> 23 1 }T
: is-a-x ( record -- flag ) seen-constant @ s" " mk-string swap msg-name+ string-text s" A.x" is= ;
T{ fun-x  23 ident-at s" A.x" const false info-term one kept-trees  0 ' is-a-x others-each -> 0 true }T
\ A name that only a Lean text may have bound: no word promises what it is.
T{ records-new s" def f := do[ do-lean[ let y := k ]lean k do-run ]do end f" text
   39 ident-at s" k" const false info-term one kept-trees others  39 seen-of seen-constant @ -> 0 0 }T
\ One that do-to:= changes has the word, and was bound where the Lean text has it.
T{ records-new s" def f := do[ do-lean[ let mut y := k ]lean 1 do-to:= y y do-run ]do end f" text
   53 seen-of dup seen-word @ swap seen-bound @  55 seen-of dup seen-word @ swap seen-bound @ -> 45 30 -1 30 }T
\ No binding is noted at a byte without a name, nor for a name that is not of this text: nothing is changed then.
: homes ( -- n ) 0 bound# 0 ?do i nth-bound binding-home @ + loop ;
T{ fun-x  24 binding-at  homes  s" z" mk-string string-text name-known  7 locals# 1- home-set  homes = -> 0 true }T
\ What is neither a variable nor a constant says nothing of the name; nor does no term.
: sort ( -- expr ) 0 box 3 1 8 ctor-n ;
T{ fun-x  25 ident-at sort false info-term one  27 ident-at 0 box false info-term array-push kept-trees others -> 0 }T
\ Lean read the name twice, for two goals say: one reading that is otherwise is enough.
T{ fun-x  23 ident-at fvar true info-term one  25 ident-at s" x" const false info-term array-push  25 ident-at fvar false info-term array-push
   kept-trees others -> 25 1 }T
\ The name of a function is a constant that is bound there; Lean has its whole declaration.
T{ fun-x  23 ident-at node-of s" x" const true info-term one kept-trees others -> 0 }T

\ ---- x.symm of a variable x: the constant Eq.symm at the place of x, and x by itself below it.
: dotted-x ( -- ) records-new s" def f := Nat explicit: x x.symm fun end f" text ;   \ 23, 25
: symm-at ( parts from c-addr u -- tree ) 2>r s" x.symm" ident-of 2r> const applied false empty info-over ;
: symm-over ( parts c-addr u -- tree ) 25 -rot symm-at ;
: x-below ( expr -- parts ) 25 ident-at swap false info-term in-tail ;
T{ dotted-x  fvar x-below s" Eq.symm" symm-over one kept-trees others -> 0 }T
T{ dotted-x  none s" Mode.x.symm" symm-over one kept-trees others -> 25 1 }T   \ no x there: the whole is a constant
T{ dotted-x  s" Mode.x" const x-below s" Mode.symm" symm-over one kept-trees others
   25 seen-of seen-constant @ s" " mk-string swap msg-name+ string-text s" Mode.x" is= -> 25 1 true }T
\ A name for which Lean has none, as in a syntax that a program made, is no x.symm: the constant counts.
: nameless-at ( from -- stx ) false place-info 0 box 0 box 0 box 3 4 0 ctor-n ;
T{ dotted-x  fvar x-below 25 nameless-at s" Eq.symm" const false empty info-over one kept-trees others -> 25 1 }T
\ Each reading by itself, and one in the other; what stands around them has its own.
T{ dotted-x  fvar x-below s" Eq.symm" symm-over one  none s" Mode.x.symm" symm-over array-push kept-trees others -> 25 1 }T
T{ dotted-x  none s" Mode.x.symm" symm-over one  fvar x-below s" Eq.symm" symm-over array-push kept-trees others -> 25 1 }T
T{ dotted-x  fvar x-below s" Eq.symm" symm-over in-tail s" Eq.symm" symm-over one kept-trees others -> 0 }T
T{ dotted-x  none s" Mode.x.symm" symm-over one 25 ident-at fvar false info-term array-push leaves s" Eq.symm" symm-over one kept-trees others -> 25 1 }T
\ The x below one of another place is not the outer one's.
T{ records-new s" def f := Nat explicit: x x.symm x.symm = fun end f" text
   32 ident-at fvar false info-term in-tail 32 s" Eq.symm" symm-at in-tail s" Mode.x.symm" symm-over one kept-trees others -> 25 1 }T
T{ dotted-x  25 ident-at fvar false info-term one  none s" Mode.x.symm" symm-over array-push leaves s" Eq.symm" symm-over one kept-trees others -> 25 1 }T

\ ---- An older variable. Here the word at 29 binds the x of 39, and the one of 23 is older:
\ variable 1 in Lean's records, and 2 is the new one.
: two-x ( -- ) records-new s" def f := Nat explicit: x Nat explicit: x x fun x + fun end f" text ;   \ 23, 39, 41, 47
: x1 ( -- lctx ) empty 1 s" x" knows ;
: x2 ( -- lctx ) x1 2 s" x" knows ;
: term-at ( from lctx -- tree ) 2>r 2r@ drop ident-at s" Nat" const false r> info-in rdrop ;
: old-x ( -- tree ) 41 ident-at 1 variable# false x1 info-in ;
: new-x ( -- tree ) 41 ident-at 2 variable# false x2 info-in ;
: given ( n -- tree ) 39 ident-at swap variable# true x2 info-in ;
T{ two-x  25 x1 term-at one old-x array-push kept-trees others -> 41 1 }T
: given-from ( record -- from ) given-by seen-from @ ;
T{ two-x  25 x1 term-at one old-x array-push kept-trees  0 ' given-from others-each -> 0 39 }T
T{ two-x  25 x1 term-at one 2 given array-push new-x array-push kept-trees others -> 0 }T
\ Renewed by a match, once or twice: the older one is meant, and Lean has it by another id.
: x3 ( -- lctx ) x2 3 s" x" knows ;
: x-of ( n -- tree ) 41 ident-at swap variable# false x3 info-in ;   \ variable n at 41
T{ two-x  25 x1 term-at one 3 1 renewal array-push 3 x-of array-push kept-trees others -> 41 1 }T
T{ two-x  25 x1 term-at one 3 x-of array-push 3 1 renewal array-push kept-trees others -> 41 1 }T
T{ two-x  25 x1 term-at one 2 1 renewal array-push 3 2 renewal array-push 3 x-of array-push kept-trees others -> 41 1 }T
\ Of the one that the word gave, or of none that was there: it is not older. So is one that
\ is at the name too before it was renewed the last time, though an older one before that.
T{ two-x  25 x1 term-at one 2 given array-push 3 2 renewal array-push 3 x-of array-push kept-trees others -> 0 }T
T{ two-x  25 x1 term-at one 3 2 renewal array-push 3 x-of array-push kept-trees others -> 0 }T
T{ two-x  25 x1 term-at one 2 given array-push 2 1 renewal array-push 3 2 renewal array-push 3 x-of array-push kept-trees others -> 0 }T
T{ two-x  25 x1 term-at one 3 given array-push 3 1 renewal array-push 3 x-of array-push kept-trees others -> 0 }T
\ Two that name each other, as `cases` on x = y can write them: it ends, with each asked.
T{ two-x  25 x1 term-at one 3 2 renewal array-push 2 3 renewal array-push 3 x-of array-push kept-trees others -> 0 }T
T{ two-x  25 x1 term-at one 3 1 renewal array-push 1 3 renewal array-push 3 x-of array-push kept-trees others -> 41 1 }T
\ Of two records for one id the first counts, which is that of its making.
T{ two-x  25 x1 term-at one 3 1 renewal array-push 3 2 renewal array-push 3 x-of array-push kept-trees others -> 41 1 }T
T{ two-x  25 x1 term-at one 3 2 renewal array-push 3 1 renewal array-push 3 x-of array-push kept-trees others -> 0 }T
\ Another variable's renewal says nothing of this one.
T{ two-x  25 x1 term-at one 2 1 renewal array-push 3 x-of array-push kept-trees others -> 0 }T
\ What Lean has at the name too is what the word gave: the same one, by-obtain[ x ] of x.
T{ two-x  25 x1 term-at one 1 given array-push old-x array-push kept-trees others -> 0 }T
T{ two-x  25 x1 term-at one 39 ident-at 1 variable# false x1 info-in array-push old-x array-push kept-trees others -> 0 }T   \ of a pattern
\ Two goals: given for one and lost for the other, in any order.
T{ two-x  25 x1 term-at one 2 given array-push old-x array-push new-x array-push kept-trees others -> 41 1 }T
T{ two-x  25 x1 term-at one 2 given array-push new-x array-push old-x array-push kept-trees others -> 41 1 }T
\ A step that does not say what it gives: it is new, as it was not there before.
T{ two-x  25 x1 term-at one new-x array-push kept-trees others -> 0 }T
\ One that was there by another name has been given this one.
T{ two-x  25 empty 1 s" y" knows term-at one old-x array-push kept-trees others -> 0 }T
\ Nor is one whose own context does not know it.
T{ two-x  25 x1 term-at one 41 ident-at 1 variable# false empty info-in array-push kept-trees others -> 0 }T
\ The last context up to the word counts, the word's own too, and none behind it.
T{ two-x  9 x1 term-at one 25 empty term-at array-push old-x array-push kept-trees others -> 0 }T
T{ two-x  9 empty term-at one 25 x1 term-at array-push old-x array-push kept-trees others -> 41 1 }T
T{ two-x  25 x1 term-at one 9 empty term-at array-push old-x array-push kept-trees others -> 41 1 }T
T{ two-x  25 empty term-at one 29 x1 term-at array-push old-x array-push kept-trees others -> 41 1 }T
T{ two-x  25 empty term-at one 30 x1 term-at array-push old-x array-push kept-trees others -> 0 }T
T{ two-x  old-x one kept-trees others -> 0 }T   \ none before it: nothing is known
\ Several at one place, one for each goal; but not one in another, which can know the new ones.
T{ two-x  29 empty term-at one 29 x1 term-at array-push 29 empty term-at array-push old-x array-push kept-trees others -> 41 1 }T
: within ( from parts lctx -- tree ) 2>r dup ident-at s" Nat" const false r> r> -rot 2>r >r swap drop r> 2r> info-over ;
T{ two-x  29 x1 term-at in-tail 29 ident-at s" Nat" const false empty info-over one old-x array-push kept-trees others -> 0 }T
T{ two-x  29 x1 term-at in-tail 25 ident-at s" Nat" const false empty info-over one old-x array-push kept-trees others -> 41 1 }T
\ Of a step the contexts of its goals, each of them.
T{ two-x  29 empty one x1 array-push step one old-x array-push kept-trees others -> 41 1 }T
T{ two-x  29 x1 one empty array-push step one old-x array-push kept-trees others -> 41 1 }T
T{ two-x  29 empty one empty array-push step one old-x array-push kept-trees others -> 0 }T
T{ two-x  29 mk-empty-array step one old-x array-push kept-trees others -> 0 }T
\ What Lean's steps say of a part, | refl =>, they say when its names are given.
T{ two-x  25 empty term-at one 29 x1 one part array-push old-x array-push kept-trees others -> 0 }T
T{ two-x  25 empty term-at one 29 x1 one step array-push old-x array-push kept-trees others -> 41 1 }T
\ The x of 47 is the one of 23 by the words: Lean has it so.
T{ two-x  25 x1 term-at one 23 ident-at 1 variable# true x1 info-in array-push  47 ident-at 1 variable# false x1 info-in array-push kept-trees others -> 0 }T
\ A variable that do-to:= changes: the name there and behind it stands for that of do-mut:=,
\ and Lean renews the variable from that one.
: changed ( -- ) records-new s" def f := do[ 0 do-mut:= x 1 do-to:= x x do-run x do-to:= x x do-run ]do end f" text ;
: x-at ( n from -- tree ) ident-at swap variable# false x3 info-in ;
T{ changed  24 seen-of seen-bound @ 36 seen-of seen-bound @ 38 seen-of seen-bound @ 57 seen-of seen-bound @ 59 seen-of seen-bound @ -> 24 24 24 24 24 }T
T{ changed  38 seen-of given-by seen-word @  rd rd-bound slab-count -> 15 3 }T
T{ changed  14 empty term-at one 1 24 x-at array-push 26 x1 term-at array-push 2 1 renewal array-push 2 36 x-at array-push 3 1 renewal array-push 3 38 x-at array-push kept-trees others -> 0 }T
T{ changed  14 x1 term-at one 2 24 x-at array-push 3 1 renewal array-push 3 38 x-at array-push kept-trees others -> 38 1 }T
\ Two at once.
T{ records-new s" def f := do[ 0 do-mut:= x 1 do-mut:= y 1 do-to:= tuple[ x y ] y do-run ]do end f" text
   56 seen-of seen-bound @ 58 seen-of seen-bound @ 62 seen-of seen-bound @ -> 24 37 37 }T
T{ records-new s" def f := do[ 0 do-mut:= x 1 do-to:= struct[ field x field k ] x do-run ]do end f" text
   50 seen-of seen-bound @ 58 seen-of seen-bound @ 62 seen-of seen-bound @ -> 24 58 24 }T
\ g of where-def g is bound twice at its byte; the first is the one that is asked about.
T{ records-new s" def f := g where-def g := 1 end g end f" text
   21 binding-at binding-by @  21 seen-of seen-word @ =  21 binding-at 0 nth-bound = -> true true }T
\ `this` is no other name. One without a type, _ explicit: x in a field, can be the older
\ variable itself; Lean does not say so.
T{ records-new s" def f := Nat explicit: this this fun end f" text
   9 empty 1 s" this" knows term-at one  28 ident-at 1 variable# false empty 1 s" this" knows info-in array-push kept-trees others -> 28 1 }T
T{ records-new s" def f := Nat explicit: x _ explicit: x x fun x + fun end f" text
   9 x1 term-at one 39 ident-at 1 variable# false x1 info-in array-push kept-trees others  39 seen-of given-by -> 0 0 }T
: given-word ( record -- word ) given-by seen-word @ ;
T{ fun-x  23 ident-at fvar true info-term one  25 ident-at s" x" const false info-term array-push kept-trees
   0 ' given-word others-each -> 0 13 }T
: bound-at ( from -- from' )   \ where the name there was bound; -2: it is no variable
  seen-of dup if seen-bound @ else drop -2 then ;
\ h of [ h | k ] is for one goal, and the h in the other goal is the older one; but not if
\ Lean gave no h at all, or if k has the name h too.
: h1 ( -- lctx ) empty 1 s" h" knows ;
: older-h ( given .. use -- trees )   \ Lean has an h at the use, older than the pattern
  >r 14 h1 term-at one swap ?dup if array-push then
  r> ident-at 1 variable# false h1 info-in array-push ;
: h-given ( from -- tree ) ident-at 2 variable# true h1 info-in ;
: h-or-k ( -- ) records-new s" def f := by u by-rcases[ h | k ] h by-exact by-end end f" text ;
T{ h-or-k  25 h-given 33 older-h kept-trees others  h-or-k 0 33 older-h kept-trees others -> 0 33 1 }T
T{ records-new s" def f := by u by-rcases[ h | h ] h by-exact by-end end f" text  29 h-given 33 older-h kept-trees others -> 33 1 }T
: some-at ( from -- flag ) seen-of seen-some @ ;
T{ records-new s" def f := by u by-rcases[ h | << h k >> ] h by-exact by-end end f" text  25 some-at 32 some-at 34 some-at -> false false true }T
T{ records-new s" def f := by u by-rcases[ << h | k j >> ] h by-exact by-end end f" text  28 some-at 32 some-at 34 some-at -> true true false }T
\ Behind a step that takes h away the name is the older one's.
T{ records-new s" def f := by u by-have:= h by-clear[ h ] h by-exact by-end end f" text  24 bound-at 40 bound-at 40 seen-of given-by -> 24 36 0 }T
T{ records-new s" def f := by u by-have:= h h by-clear h by-exact by-end end f" text  37 bound-at 37 seen-of given-by -> 26 0 }T
\ So is that of a step that takes h apart; the pattern can give it anew.
T{ records-new s" def f := by u by-have:= h h by-rcases[ << a h >> ] h by-exact by-end end f" text  26 bound-at 44 bound-at 51 bound-at -> 24 44 44 }T
T{ records-new s" def f := by u by-have:= h h u by-rcases[ << << a c >> << b d >> >> ] h by-exact by-end end f" text  69 bound-at 69 seen-of given-by -> 26 0 }T
T{ records-new s" def f := by u by-have:= h h by-cases h by-exact by-end end f" text  37 bound-at 37 seen-of given-by -> 26 0 }T
T{ records-new s" def f := by u by-obtain[ << a b >> ] u by-exact by-end end f" text  37 bound-at -> -2 }T
\ The m of if:[ is the first value's; in the second it is the older one, or no variable,
\ and what that value binds itself stays.
T{ records-new s" def f  Nat explicit: m  Nat := 1 if:[ m ] m m then-else end f" text  38 bound-at 42 bound-at 44 bound-at -> 38 38 21 }T
T{ records-new s" def f := 1 if:[ m ] m m then-else end f" text  20 bound-at 22 bound-at -> 16 -2 }T
T{ records-new s" def f := 1 if:[ m ] m var: m m fun then-else end f" text  27 bound-at 29 bound-at -> 27 27 }T
\ All is given back: what a text keeps, and what one question makes.
T{ :noname two-x 25 x1 term-at one 2 given array-push old-x array-push 29 x1 one step array-push 3 1 renewal array-push 3 x-of array-push kept-trees ['] drop others-each  records-new ; leaked-by -> 0 }T
\ Also of a command that an error of ours left in the middle: the next one lets it go.
T{ :noname older-new 2 1 renewal dup 0 ctor-get 0 ctor-get renewal-met dec  0 box 5 context-met  older-new older-free ; leaked-by -> 0 }T

\ Nothing recorded, or only other things: steps that were not run, and what a macro made.
T{ fun-x  mk-empty-array kept-trees others  fun-x  other one hole array-push kept-trees others -> 0 0 }T
T{ fun-x  23 made-at s" x" const false info-term one  25 ident-at node-of s" x" const false info-term array-push
   0 box s" x" const false info-term array-push  kept-trees others -> 0 }T
T{ fun-x  24 ident-at s" x" const false info-term one kept-trees others -> 0 }T   \ no name of the text
\ A command that was read and never elaborated.
T{ fun-x others -> 0 }T

\ ---- Wherever in Lean's trees it stands.
: wrong-x ( -- tree ) 25 ident-at s" x" const false info-term ;
T{ fun-x wrong-x around one kept-trees others  fun-x wrong-x below below one kept-trees others -> 25 1 25 1 }T
T{ fun-x clean wrong-x in-tail awaiting-none mk-empty-array state kept others -> 25 1 }T
\ In a proof that Lean made beside the rest.
T{ fun-x clean none wrong-x awaiting mk-empty-array state kept others -> 25 1 }T
T{ fun-x clean none other wrong-x of-one-hash mk-empty-array state kept others -> 25 1 }T

\ ---- A command with an error of Lean's is refused for that, and for nothing else.
T{ fun-x wrong wrong-x in-tail awaiting-none mk-empty-array state kept others -> 0 }T
T{ fun-x clean wrong-x in-tail awaiting-none wrong mk-empty-array task-of one state kept others -> 0 }T
T{ fun-x clean wrong-x in-tail awaiting-none clean wrong mk-empty-array task-of one task-of one state kept others -> 0 }T
T{ fun-x clean wrong-x in-tail awaiting-none clean mk-empty-array task-of one state kept others -> 25 1 }T
\ Of one that runs another inside (#guard_msgs) the last state counts.
T{ fun-x mk-empty-array kept-trees wrong-x one kept-trees others -> 25 1 }T

\ ---- Several commands; and a new text has none of the names before it.
: two-defs ( -- c-addr u ) s" def f := Nat explicit: x x fun end f  def g := Nat explicit: y y fun end g" ;
: def-read ( n -- )   \ the command of them that begins there
  two-defs rot command-read drop command-text 2drop variables-noted ;
T{ records-new  0 def-read  mk-empty-array kept-trees  read-to def-read
   63 ident-at s" y" const false info-term one kept-trees others -> 63 1 }T
T{ records-new  0 def-read  25 ident-at s" x" const false info-term one kept-trees  read-to def-read
   mk-empty-array kept-trees others -> 25 1 }T
\ A command behind the last one, which nobody read, as Lean has for the end of a text.
: none-kept ( -- ) mk-empty-array kept-trees ;
T{ records-new  ' none-kept catch  others -> -2 0 }T
T{ records-new wrong-x one 0 box rc rc-commands held+ kept-trees others -> 0 }T

\ ---- Which names a text binds, and which are only named.
T{ fun-x 23 bound-at 25 bound-at 27 bound-at 13 bound-at -> 23 23 23 -2 }T
\ The label of a case is no variable, whatever hypothesis is called so, and binds none.
T{ records-new s" theorem t Nat explicit: nil  nil nil = := by nil by-cases-with | nil | cons a => a by-exact by-end by-end end t" text
   65 bound-at 71 bound-at 76 bound-at 81 bound-at -> -2 -2 76 76 }T
T{ records-new s" theorem t Nat explicit: nil  nil nil = := by by-case: nil a => a by-exact by-end by-end end t" text
   54 bound-at 58 bound-at 63 bound-at -> -2 58 58 }T
\ A field without a type is an inherited one, which gets its value here: no new name.
T{ records-new s" structure B extends[ A ] where field n := 3 field k Nat end B" text  37 bound-at 50 bound-at -> -2 50 }T
\ The rfl of by-rintro puts an equation in, and that of by-intro is a name.
T{ records-new s" theorem t 0 0 = := by by-rintro: rfl by-rfl by-end end t" text  rd rd-bound slab-count
   records-new s" theorem t 0 0 = := by by-intro: rfl by-rfl by-end end t" text  rd rd-bound slab-count -> 0 1 }T
T{ records-new s" theorem t 0 0 = := by by-congr! with[ h ] h by-exact by-end end t" text  38 bound-at 42 bound-at 38 seen-of seen-word @ -> 38 38 22 }T
\ The newest of a name: x inside is another one.
T{ records-new s" def f := Nat explicit: x Nat explicit: x x fun x + fun end f" text 23 bound-at 39 bound-at 41 bound-at 47 bound-at -> 23 39 39 23 }T
\ open[ ] and only[ ] name what is there.
T{ records-new s" open[ A B ]" text 6 bound-at 8 bound-at -> -2 -2 }T
\ A field alone in a pattern binds its name whatever else is called so; a label binds none.
T{ records-new s" def f := match[ x | struct[ field some field b := c ] => some ] end f" text
   34 bound-at 45 bound-at 50 bound-at 57 bound-at -> 34 -2 50 34 }T
\ The word that binds it: the field there, the word before the name elsewhere.
T{ records-new s" def f := match[ x | struct[ field some field b := c ] => some ] end f" text 34 seen-of seen-word @  fun-x 23 seen-of seen-word @ -> 28 13 }T
.( tests/text/recorded.fs: all tests passed) cr bye
