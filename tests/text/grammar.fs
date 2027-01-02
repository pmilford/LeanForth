\ Unit tests of grammar.fs without Lean: macro, elab, macro_rules, elab_rules and simproc_decl
\ (docs/user/LF_PROGRAMS.md, "Commands that define grammar").
include ../support/tester.fs
include ../support/checks.fs
require ../../src/text/rows.fs
lf-text order+   lf-text-private order+

\ ---- The double: `double` takes a value.
: takes-double ( c-addr u -- n ) s" double" compare if takes-unknown else 1 then ;
' takes-double is takes-of
include ./reading.fs
: as-made ( c-addr u c-addr2 u2 -- flag )   \ the text made, blanks and lines as they are
  2>r result text-command = if 2r> is= else 2drop 2r> 2drop false then ;
\ v is the value of def f, which Lean reads as c-addr2 u2.
create one-value 1000 allot   variable one-value#
: put+ ( c-addr u -- ) tuck one-value one-value# @ + swap move  one-value# +! ;
: in-def ( c-addr u before-addr before-u after-addr after-u -- c-addr' u' )
  2>r 0 one-value# ! put+ put+ 2r> put+  one-value one-value# @ ;
: means ( c-addr u c-addr2 u2 -- flag )
  2>r s" def f := " s"  end f" in-def 2r>
  2>r result text-command <> if cr type 2r> 2drop false exit then
  squeezed s" def f := " nip /string  2dup 2r> is= dup 0= if >r cr type cr r> else nip nip then ;
: meaningless ( c-addr u c-addr2 u2 -- from flag )   \ from: counted from the value's begin
  2>r s" def f := " s"  end f" in-def 2r> refused-with swap s" def f := " nip - swap ;

: acts ( -- n ) 0 [: 2@ nip by-word = if 1+ then ;] acts-each ;

\ ---- macro and elab: Lean's pattern, and behind := a value with its names.
T{ s\" macro \"one\" : term := `( 1 ) end macro" s\" macro \"one\" : term => `( 1 )" reads  acts
   s\" macro (name := m) \"one\" double:term : term := double 1 $ end macro" s\" macro (name := m) \"one\" double:term : term => double 1" reads
   s\" elab \"one\" double:term,+ : term <= n := double n $ end elab" s\" elab \"one\" double:term,+ : term <= n => double n" reads -> true 1 true true }T
\ A name without a category is no variable, nor what stands in parentheses, nor the last behind the colon.
T{ s\" macro \"one\" double : term := 1 double end macro" s\" macro \"one\" double : term => double 1" reads
   s\" macro \"one\" (double:term)? : term := 1 double end macro" s\" macro \"one\" (double:term)? : term => double 1" reads
   s\" elab \"one\" : double := 1 double end elab" s\" elab \"one\" : double => double 1" reads
   s\" elab \"one\" : term <= double := 1 double end elab" s" this value is left over" refused-with nip -> true true true true }T
T{ s" macro := 1 end macro" s" a pattern stands before ':='" refused-with nip  s\" macro \"a\" : term := end macro" s" a value is missing: 'end' takes 1" refused-with nip
   s\" macro \"a\" : term 1 end macro" s" no ':=' ends this pattern" refused-with nip  s\" macro \"a\" : term := 1 end elab" s" this must be 'macro'" refused-with nip
   -> true true true true }T
\ Nothing stands behind <= : Lean refuses it, and no name is looked for. (A piece 0 would be
\ read before the first one: here double lies there, and would be a variable then.)
lf-lib-private order+
create with-none 4000 cells allot   with-none 4000 cells erase
T{ pieces-clear  pc pc-pieces slab-block @ pc pc-pieces slab-room-units @
   with-none /piece +  4000 cells /piece / 1-  pc pc-pieces slab-block!
   s" double" 0 piece piece-word 2!  locals#
   0 closed whole s" term" 0 4 token part+ s" <=" 5 7 token part+ expected-named
   locals# = -rot pc pc-pieces slab-block! -> true }T
T{ s\" macro \"one\" : term <= := 1 end macro" s\" macro \"one\" : term <= => 1" reads -> true }T
previous
\ What its names were is over with it.
T{ s\" macro \"a\" double:term : term := double end macro" result nip nip  s" def f := 1 double end f" s" def f := double 1" reads -> text-command true }T

\ ---- macro_rules and elab_rules.
T{ s" macro_rules | `( $double ) => double 1 $ end macro_rules" s" macro_rules | `( $double ) => double 1" reads  acts
   s" macro_rules (kind := k) | 0 => 1 | n => n end macro_rules" s" macro_rules (kind := k) | 0 => 1 | n => n" reads
   s" elab_rules : term <= double | 0 => double 1 $ | 1 => double end elab_rules" s" elab_rules : term <= double | 0 => double 1 | 1 => double" reads
   -> true 1 true true }T
T{ s" macro_rules 1 end macro_rules" s" no '|' ends this pattern" refused-with nip  s" macro_rules | 0 end macro_rules" s" '=>' and a value are missing" refused-with nip
   s" macro_rules | 0 => 1 end elab_rules" s" this must be 'macro_rules'" refused-with nip -> true true true }T

\ ---- simproc_decl: one value before :=, the pattern.
T{ s" simproc_decl foo _ double := 1 end foo" s" simproc_decl foo ( double _ ) := 1" reads  s" dsimproc_decl foo 1 := 2 end foo" s" dsimproc_decl foo ( 1 ) := 2" reads
   s" simproc foo 1 := 2 end foo" s" simproc foo ( 1 ) := 2" reads -> true true true }T
T{ s" simproc_decl foo 1 2 := 3 end foo" s" this value is left over: one statement at most" refused-with nip  s" simproc_decl foo 1 end foo" s" ':=' and a value are missing" refused-with nip
   s" def g 1 := 2 end g" s" def g : 1 := 2" reads -> true true true }T
\ ---- initialize: actions behind ← , or behind _ .
T{ s" initialize f Nat ← 1 do-run end f" s" initialize f : Nat ← 1" reads  s" initialize _ 1 do-run 2 do-run end initialize" s" initialize 1 2" reads
   s" private builtin_initialize _ 1 do-run end builtin_initialize" s" private builtin_initialize 1" reads -> true true true }T
T{ s" initialize f Nat := 1 end f" s" '←' and actions stand behind this type" refused-with nip  s" initialize f Nat ← 1 end f" s" this value is left over: no word behind it takes it" refused-with nip
   s" initialize f Nat ← end f" s" " refused-with nip  s" initialize f ← 1 do-run end f" s" " refused-with nip
   s" initialize _ 1 do-run end f" s" this must be 'initialize'" refused-with nip  s" def f Nat ← 1 end f" s" '←' stands behind the type of initialize" refused-with nip
   s" initialize f Nat end f" s" ':=' and a value are missing" refused-with nip -> true true true true true true true }T

\ ---- where-def: functions behind the value, which it can name; one takes nothing, even where the library's `double` does.
T{ s" def f := g where-def g := 1 end g end f" s" def f := g where g := 1" reads
   s" def f := 1 where-def double Nat := double end double where-def h := double 2 $ end h end f" s" def f := 1 where double : Nat := double h := double 2" reads
   s" def f | 0 => 1 where-def g Nat | 0 => 1 | n => n end g end f" s" def f | 0 => 1 where g : Nat | 0 => 1 | n => n" reads -> true true true }T
T{ s" def f := 1 /-- d -/ where-def g := 1 end g /-- e -/ @[ simp ] where-def h := 1 end h end f" s" def f := 1 where /-- d -/ g := 1 /-- e -/ @[ simp ] h := 1" reads
   s" def f := 1 termination-by 2 where-def g := 3 termination-by 4 end g end f" s" def f := 1 termination_by 2 where g := 3 termination_by 4" reads
   s" def f := 1 where-def g := 3 termination-by[ x ] x decreasing-by by-rfl end g end f" s" def f := 1 where g := 3 termination_by x => x decreasing_by rfl" reads
   s" def f := by by-rfl where-def g 1 := by by-rfl end g end f" s" def f := by rfl where g : 1 := by rfl" reads -> true true true true }T
\ `double` outside of them is the library's again.
T{ s" def f := 1 where-def double := 1 end double end f" result nip nip  s" def g := 1 double end g" s" def g := double 1" reads -> text-command true }T
T{ s" def f where-def g := 1 end g end f" s" this stands behind the value" refused-with nip  s" def f := 1 where-def g := 1 end f" s" this must be 'g'" refused-with nip
   s" def f := 1 where-def g end g end f" s" ':=' and a value are missing" refused-with nip  s" def f := 1 where-def g := 1 end g 2 end f" s" this value is left over: no word behind it takes it" refused-with nip
   s" def f := 1 where-def g := 1 2 end g end f" s" this value is left over" refused-with nip  s" def f := 1 where-def g termination-by 1 end g end f" s" ':=' and a value are missing" refused-with nip
   s" def f := 1 /-- d -/ def g := 1 end g" s" 'f' is not closed" refused-with  s" def f := 1 @[ simp ] def g := 1 end g" s" 'f' is not closed" refused-with -> true true true true true true 11 true 11 true }T
.( tests/text/grammar.fs: all tests passed) cr bye
