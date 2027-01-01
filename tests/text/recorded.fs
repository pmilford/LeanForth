\ Unit tests of src/text/recorded.fs: which names of a text Lean has otherwise than its
\ words do. Lean's records are made by hand here, by its own layout; that Lean makes such
\ ones is tested with the seeds (tests/elab/text/other-names.lf, bound-names.lf).
include ./trees.fs
include ./reading.fs
:noname ( c-addr u -- flag ) s" some" compare 0<> ; is pattern-variable?

\ ---- Lean's objects.
: place-info ( from synthetic? -- info )   \ of a token of one byte
  if dup box swap 1+ box 1 2 1 ctor-n exit then
  0 box over box 0 box 3 pick 1+ box 0 4 0 ctor-n nip ;
: ident-at ( from -- stx ) false place-info 0 box 0 box 0 box 3 4 0 ctor-n ;
: made-at ( from -- stx ) true place-info 0 box 0 box 0 box 3 4 0 ctor-n ;   \ by a macro
: node-of ( stx -- stx ) >r 0 box 0 box mk-empty-array r> array-push 1 3 0 ctor-n ;
: fvar ( -- expr ) 0 box 1 1 8 ctor-n ;
: const ( c-addr u -- expr ) dotted 0 box 4 2 8 ctor-n ;
: applied ( expr -- expr ) 0 box 5 2 8 ctor-n ;
: noted ( expr -- expr ) 0 box swap 10 2 8 ctor-n ;
: leaves ( array -- parray )   \ one in the tail, the others two nodes deep
  mk-empty-array swap 1 ctor-1 array-push 0 ctor-1
  mk-empty-array swap array-push 0 ctor-1  mk-empty-array 0 2 0 ctor-n ;
: none ( -- parray ) mk-empty-array leaves ;
: one ( x -- array ) mk-empty-array swap array-push ;
: in-tail ( x -- parray ) mk-empty-array 0 ctor-1 swap one 0 2 0 ctor-n ;
: info-term ( stx expr binder? -- tree )
  {: stx e binder? :}
  0 box stx 0 ctor-2  0 box 0 box e 0 4 2 ctor-n  binder? 1 and swap 4 cells u8-field!
  1 ctor-1 none 1 ctor-2 ;
: other ( -- tree ) 0 box 0 ctor-1 none 1 ctor-2 ;   \ of a tactic: no name
: around ( tree -- tree ) 0 box swap 0 ctor-2 ;   \ a context
: below ( tree -- tree ) 0 box 0 ctor-1 swap in-tail 1 ctor-2 ;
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
T{ fun-x  23 ident-at s" A.x" const false info-term one kept-trees
   0 [: seen-constant @ s" " mk-string swap msg-name+ string-text s" A.x" is= ;] others-each -> 0 true }T
\ A name that only a Lean text may have bound: no word promises what it is.
T{ records-new s" def f := do[ do-lean[ let y := k ]lean k do-run ]do end f" text
   39 ident-at s" k" const false info-term one kept-trees others  39 seen-of seen-how @ -> 0 as-constant }T
\ Not where Lean has both there: h.symm is a constant at the place of the variable h.
T{ fun-x  23 ident-at fvar true info-term one  25 ident-at s" x" const false info-term array-push  25 ident-at fvar false info-term array-push
   kept-trees others -> 0 }T
\ The name of a function is a constant that is bound there; Lean has its whole declaration.
T{ fun-x  23 ident-at node-of s" x" const true info-term one kept-trees others -> 0 }T
\ Lean gave the name to nothing, and reads another one further on: the older x, 23, where
\ the text means the x of 39. Where there is no older one it is the new one.
: two-x ( -- ) records-new s" def f := Nat explicit: x Nat explicit: x x fun x + fun end f" text ;   \ 23, 39, 41, 47
T{ two-x  41 ident-at fvar false info-term one kept-trees others -> 41 1 }T
T{ two-x  41 ident-at fvar false info-term one kept-trees  0 [: lost-name seen-from @ ;] others-each -> 0 39 }T
T{ two-x  39 ident-at fvar true info-term one  41 ident-at fvar false info-term array-push kept-trees others -> 0 }T
T{ two-x  39 ident-at fvar false info-term one  41 ident-at fvar false info-term array-push kept-trees others -> 0 }T   \ of a pattern
T{ two-x  47 ident-at fvar false info-term one kept-trees others  fun-x  25 ident-at fvar false info-term one kept-trees others -> 0 0 }T
\ `this` is always there: Lean gives it to what has no name. A name without a type can be
\ the older variable itself, _ explicit: x in a field; Lean does not say so.
T{ records-new s" def f := Nat explicit: this this fun end f" text  28 ident-at fvar false info-term one kept-trees others -> 28 1 }T
T{ records-new s" def f := Nat explicit: x _ explicit: x x fun x + fun end f" text  39 ident-at fvar false info-term one kept-trees others
   37 seen-of seen-word @ -> 0 27 }T
T{ fun-x  23 ident-at fvar true info-term one  25 ident-at s" x" const false info-term array-push kept-trees
   0 [: lost-name ;] others-each -> 0 0 }T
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
T{ records-new s" def f := Nat explicit: x x fun end f  def g := Nat explicit: y y fun end g" 0 command-read drop command-text 2drop variables-noted
   mk-empty-array kept-trees  read-to >r
   s" def f := Nat explicit: x x fun end f  def g := Nat explicit: y y fun end g" r> command-read drop command-text 2drop variables-noted
   63 ident-at s" y" const false info-term one kept-trees others -> 63 1 }T
T{ records-new wrong-x one 0 box rc rc-commands held+ kept-trees others -> 0 }T

\ ---- Which names a text binds, and which are only named.
: bound-at ( from -- from' )   \ where the name there was bound; -2: it is no variable
  seen-of dup if seen-bound @ else drop -2 then ;
T{ fun-x 23 bound-at 25 bound-at 27 bound-at 13 bound-at -> 23 23 23 -2 }T
\ injection and wlog do not tell Lean of their names, and always give them: no older one is
\ looked for. split_ifs is silent too, but can lose one.
: over? ( from -- flag ) seen-of seen-over @ 0<> ;
T{ records-new s" theorem t 0 0 = := by by-intro: h by-split-ifs with[ h ] h by-injection with[ h ] h by-cases: h h by-wlog: h by-end end t" text
   32 over? 53 over? 78 over? 94 over? 107 over? -> false true false true false }T
\ A name twice in one list is one for each of two goals: no older one, but for the h of the list before.
T{ records-new s" theorem t 0 0 = := by by-split-ifs with[ h x h ] by-split-ifs with[ h y y ] h by-exact by-end end t" text
   41 over? 43 over? 45 over? 68 over? 70 over? 72 over? -> false false false true false false }T
\ The rfl of by-rintro puts an equation in, and that of by-intro is a name.
T{ records-new s" theorem t 0 0 = := by by-rintro: rfl by-rfl by-end end t" text  rd rd-bound slab-count
   records-new s" theorem t 0 0 = := by by-intro: rfl by-rfl by-end end t" text  rd rd-bound slab-count -> 0 1 }T
T{ records-new s" theorem t 0 0 = := by by-congr! with[ h ] h by-exact by-end end t" text  38 bound-at 42 bound-at 38 seen-of seen-word @ -> 38 38 32 }T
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
