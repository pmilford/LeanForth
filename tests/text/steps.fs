\ Unit tests of src/text/steps.fs, without Lean: each word for a step, the lines and columns
\ of the blocks in Lean's text, the names that steps bring, and every refusal.
include ../support/tester.fs
include ../support/checks.fs
require ../../src/text/rows.fs
lf-text order+

\ ---- The double: names and the values they take, signs and how they bind.
: is= ( c-addr u c-addr2 u2 -- flag ) compare 0= ;
: takes-double ( c-addr u -- n )
  2dup s" double" is= >r s" h1" is= r> or if 1 else takes-unknown then ;
' takes-double is takes-of
: sign-double ( c-addr u -- level left right true | false )
  2dup sign-row? if 2>r >r 2drop r> 2r> true exit then
  s" =" is= if 50 51 51 true else false then ;
' sign-double is sign-of

\ A | in the texts below is a line end of Lean's text.
create made 4000 allot   variable made#
: kept ( c-addr u -- )
  dup made# ! made swap move  made made# @ bounds ?do i c@ 10 = if [char] ~ i c! then loop ;
: result ( c-addr u -- n )
  0 command-read dup text-command = if command-text kept else
  dup text-refused = if refusal drop kept then then ;
create whole-text 4000 allot   variable whole#
: whole+ ( c-addr u -- ) >r whole-text whole# @ + r@ move r> whole# +! ;
\ The steps of a proof of 0 = 0, and Lean's text of them behind `by`.
: proved-by ( c-addr u -- c-addr' u' )
  0 whole# !  s" theorem t 0 0 = := by " whole+ whole+ s"  end t" whole+  whole-text whole# @ ;
: steps ( c-addr u c-addr2 u2 -- flag )
  2>r proved-by result text-command =
  made made# @ s" theorem t : 0 = 0 := by" string-prefix? and
  made made# @ 23 /string 2r> is= and  dup 0= if cr made made# @ type cr then ;
: refused-with ( c-addr u c-addr2 u2 -- from flag )   \ the place counted from the first step
  2>r proved-by result text-refused = refusal nip nip 22 - swap
  made made# @ 2r@ nip min 2r> is= and  dup 0= if cr made made# @ type cr then ;

\ ---- by-NAME.
T{ s" by-simp" s" ~ simp" steps -> true }T
T{ s" by-simp-all by-rfl" s" ~ simp_all~ rfl" steps -> true }T
T{ s" by-simp-only" s" ~ simp only" steps -> true }T
T{ s" by-exact? by-refine' by-simp?!" s" ~ exact?~ refine'~ simp?!" steps -> true }T
T{ s" a by-exact a double by-refine" s" ~ exact a~ refine double a" steps -> true }T
T{ s" a by-simpa-using a by-simpa-only-using"
   s" ~ simpa using a~ simpa only using a" steps -> true }T
T{ s" by-intro: x x by-exact" s" ~ intro x~ exact x" steps -> true }T
T{ s" by-ext: _" s" ~ ext _" steps -> true }T

\ ---- Lists.
T{ s" by-rw[ ' a b <- ]" s" ~ rw [ a , ← b ]" steps -> true }T
T{ s" by-simp-only[ ' a ] at[ h ⊢ ]" s" ~ simp only [ a ] at h ⊢" steps -> true }T
T{ s" by-simp[ '* -' a ] at[ * ]" s" ~ simp [ * , - a ] at *" steps -> true }T
T{ s" by-simp[ +contextual -zeta ]" s" ~ simp +contextual -zeta" steps -> true }T
T{ s" 2 by-nth-rw[ a ]" s" ~ nth_rw 2 [ a ]" steps  s" 1 3 by-nth-rw[ a <- ] at[ a ]" s" ~ nth_rw 1 3 [ ← a ] at a" steps -> true true }T
T{ s" a by-rw[ a ]" s" this value is left over: no word behind it takes it" refused-with  s" 1 a by-nth-rw[ a ]" s" this value is left over: no word behind it takes it" refused-with -> 0 true 0 true }T
T{ s" by-rw[ a -_ ]" s" '-_' is no word" refused-with -> 9 true }T   \ and no setting _ of Lean
T{ s" by-simp[ +contextual ' a ]" s" ~ simp +contextual [ a ]" steps -> true }T
T{ s" h by-rcases[ << y hx of[ x 1 = ] >> | c of[ a ] ]" s" ~ rcases h with ⟨ y , ( hx : x = 1 ) ⟩ | ( c : a )" steps -> true }T
T{ s" by-rintro[ hx of[ a a ] ]" s" this value is left over: one type" refused-with -> 18 true }T
T{ s" by-rintro[ hx of[ ] ]" s" a value is missing" refused-with -> 18 true }T
T{ s" by-rintro[ hx of[ a" s" a bracket is not closed" refused-with -> 20 true }T
T{ s" theorem t 0 0 = := by by-rintro[ hx of[ a" result text-refused = refusal nip nip -> true 41 }T
T{ s" by-rintro[ of[ a ] ]" s" this is not one name" refused-with -> 11 true }T
T{ s" by-rintro[ hx of[ x [ y ] = ] ]" s" ~ rintro ( hx : x = [ y ] )" steps -> true }T
T{ s" h equation: e by-cases-with | zero => by-rfl by-end" s" ~ cases e : h with~  | zero =>~   rfl" steps
   s" h equation: _ by-rcases[ a ]" s" ~ rcases _ : h with a" steps -> true true }T
T{ s" a.1 h x $ equation: e by-rcases[ << b c >> ]" s" ~ rcases a.1 , e : h x with ⟨ b , c ⟩" steps -> true }T
\ The place of a word of Lean's is the word it was made from, not the end of the pattern.
2variable sought
: this-token ( from place -- from' ) dup place-text sought 2@ is= if nip place-from @ else drop then ;
: from-of ( c-addr u token-a token-u -- from )   \ counted from the first step
  sought 2!  proved-by 0 command-read drop command-text 2drop  -1 ['] this-token places-each 22 - ;
T{ s" h by-rcases[ << y z >> ]" 2dup s" rcases" from-of -rot 2dup s" with" from-of -rot s" ⟩" from-of -> 2 2 20 }T
T{ s" h by-obtain[ << y z >> ]" s" obtain" from-of  s" h by-rcases[ y | z ]" s" rcases" from-of -> 2 2 }T
\ One name for what may be a variable: Lean's rcases gives it none, and the name would be
\ whatever was called so before.
: no-new? ( c-addr u -- flag ) s" Lean gives a variable no new name here" refused-with nip ;
T{ s" p by-obtain[ x ]" no-new?  s" Nat p by-obtain[ x ]" no-new?  s" p by-rcases[ x ]" no-new?
   s" p by-obtain[ x of[ Nat ] ]" no-new?  s" p parens by-obtain[ x ]" no-new?  s" lean[ p ]lean by-obtain[ x ]" no-new?
   s" lean[ (p) ]lean by-rcases[ x ]" no-new?  s" p by-obtain[ ( x ) ]" no-new?
   s" p q by-rcases[ << x y >> ]" no-new?  s" p h q $ by-rcases[ << x _ >> ]" no-new?
   s" by p by-exact by-end by-obtain[ x ]" no-new?  s" var: y y fun p $ by-obtain[ x ]" no-new?
   -> true true true true true true true true true true true true }T
T{ s" h p $ by-obtain[ x ]" s" ~ obtain x := h p" steps  s" h.1 by-rcases[ x ]" s" ~ rcases h.1 with x" steps
   s" h.1 p $ q $ by-obtain[ x ]" s" ~ obtain x := h.1 p q" steps  s" p equation: e by-rcases[ x ]" s" ~ rcases e : p with x" steps
   s" p by-obtain[ rfl ]" s" ~ obtain rfl := p" steps  s" p by-rcases[ _ ]" s" ~ rcases p with _" steps
   s" p by-obtain[ - ]" s" ~ obtain - := p" steps  s" p by-obtain[ x | y ]" s" ~ obtain x | y := p" steps
   s" p by-obtain[ << x y >> ]" s" ~ obtain ⟨ x , y ⟩ := p" steps
   s" p q by-rcases[ << _ << x y >> >> ]" s" ~ rcases p , q with ⟨ _ , ⟨ x , y ⟩ ⟩" steps
   -> true true true true true true true true true true }T
T{ s" equation: e by-rcases[ a ]" s" a value is missing" refused-with -> 0 true }T
T{ s" h by-simpa-using![ ' a +zeta ] h by-simpa-only-using!" s" ~ simpa +zeta [ a ] using! h~ simpa only using! h" steps -> true }T
T{ s" by-simpa-using!" s" a value is missing" refused-with -> 0 true }T
T{ s" by-simpa-using![ ' a ]" s" one value stands before a step with using" refused-with -> 21 true }T
T{ s" h by-simpa-using[ ' a ]" s" ~ simpa [ a ] using h" steps -> true }T
T{ s" by-rw[ ]" s" ~ rw [ ]" steps -> true }T
T{ s" by-exists[ a b ]" s" ~ exists a , b" steps -> true }T
T{ s" by-rw[ a a = ' a ] at[ |- ]" s" ~ rw [ a = a , a ] at |-" steps -> true }T

\ ---- suffices, set, tfae-have, choose; names behind a step; Lean's own _ for a name.
T{ s" a a by-suffices: double double by-exact" s" ~ suffices double : a from a~ exact double" steps -> true }T
T{ s" a by by-rfl by-end by-suffices: _" s" ~ suffices a by~  rfl" steps -> true }T
T{ s" a a by-tfae-have: _ a a by-tfae-have: h h by-exact" s" ~ tfae_have a := a~ tfae_have h : a := a~ exact h" steps -> true }T
T{ s" a a by-set: x with[ h ] h by-set:= y with[ <- z ] z by-exact" s" ~ set x : a := a with h~ set y := h with ← z~ exact z" steps -> true }T
T{ s" a a by-letI: '_ a by-let:= '_ a by-letI:= _ a by-haveI:= x x by-exact" s" ~ letI _ : a := a~ let _ := a~ letI := a~ haveI x := a~ exact x" steps -> true }T
T{ s" a by-choose[ x y ] x by-choose![ z ] z by-exact" s" ~ choose x y using a~ choose! z using x~ exact z" steps -> true }T
T{ s" a a by-obtain[ x | y ] x by-exact" s" ~ obtain x | y : a := a~ exact x" steps -> true }T
T{ s" a a by-convert-using with[ x << y z >> ] y by-exact" s" ~ convert a using a with x ⟨ y , z ⟩~ exact y" steps -> true }T
T{ s" a by-cases!: h h by-exact" s" ~ by_cases! h : a~ exact h" steps -> true }T
T{ s" a by-suffices: h" s" a value is missing" refused-with -> 2 true }T
T{ s" a a a by-suffices: h" s" this value is left over: a statement and one value" refused-with -> 0 true }T
T{ s" a a by-suffices: 1" s" a name must stand here" refused-with -> 17 true }T
T{ s" by-choose[ x ]" s" a value is missing" refused-with -> 0 true }T
T{ s" a a a by-obtain[ x ]" s" this value is left over: its type and what is taken apart" refused-with -> 0 true }T
T{ s" by-obtain[ x ]" s" a value is missing" refused-with -> 0 true }T
T{ s" a a a by-convert-using" s" this value is left over: a step takes one value, and one behind using" refused-with -> 0 true }T
T{ s" by-convert-using" s" a value is missing" refused-with -> 0 true }T
\ A value behind the names that it uses.
T{ s" by-filter-upwards[ a ] with[ x h ] h x $ by-using a by-exact" s" ~ filter_upwards [ a ] with x h using h x~ exact a" steps -> true }T
T{ s" a by-induction-with h x $ by-using generalizing[ x ] | one => by-rfl by-end" s" ~ induction a using h x generalizing x with~  | one =>~   rfl" steps -> true }T
T{ s" by-aesop add[ safe apply a 50% simp b c ] erase[ simp d ] by-rfl"
   s" ~ aesop ( add safe apply a , 50% simp [ b , c ] ) ( erase simp d )~ rfl" steps -> true }T
T{ s" by-aesop add[ simp ]" s" a rule's names stand behind what it is" refused-with nip -> true }T
T{ s" by-aesop add[ simp 5 ]" s" a name must stand here" refused-with nip -> true }T
T{ s" by-aesop add[ simp a" s" a name must stand here" refused-with nip -> true }T
T{ s" add[ simp a ]" s" no step stands before this word" refused-with -> 0 true }T
T{ s" 2 4 by-slice-lhs h by-exact by-end 1 by-on-goal by-rfl by-skip by-end" s" ~ slice_lhs 2 4 =>~  exact h~ on_goal 1 =>~  rfl~  skip" steps -> true }T
T{ s" by-on-goal by-rfl by-end" s" a value is missing" refused-with -> 0 true }T
T{ s" h by-on-goal by-rfl by-end" s" numbers stand before this step" refused-with nip -> true }T
T{ s" a by-using" s" no step stands before this word" refused-with -> 2 true }T
T{ s" by-rfl by-using" s" a value is missing: 'by-using' takes 1" refused-with -> 7 true }T
T{ s" by-rfl a a by-using" s" this value is left over: a step takes one value" refused-with nip -> true }T
T{ s" with[ h ]" s" no step stands before this word" refused-with -> 0 true }T
T{ s" by-rfl a with[ h ]" s" this value is left over" refused-with -> 7 true }T

\ ---- Patterns; a name in one is a name from there on: h1 takes no value then.
T{ s" by-rintro[ x << a b >> _ - ]" s" ~ rintro x ⟨ a , b ⟩ _ -" steps -> true }T
T{ s" by-rintro[ a | b c ]" s" ~ rintro ( a | b ) c" steps -> true }T
T{ s" h by-rcases[ rfl | ⟨ x y | z ⟩ ]" s" ~ rcases h with rfl | ⟨ x , y | z ⟩" steps -> true }T
T{ s" h by-obtain[ << h1 _ >> ] h1 by-exact" s" ~ obtain ⟨ h1 , _ ⟩ := h~ exact h1" steps -> true }T
T{ s" h by-obtain[ << >> ]" s" ~ obtain ⟨ ⟩ := h" steps -> true }T
T{ s" by-unfold[ f g ] at[ h ]" s" ~ unfold f g at h" steps -> true }T

\ ---- Blocks.
T{ s" { by-simp } { by-simp by-rfl }" s" ~ ·~  simp~ ·~  simp~  rfl" steps -> true }T
T{ s" by-try by-simp by-end by-rfl" s" ~ try~  simp~ rfl" steps -> true }T
T{ s" 2 by-iterate by-simp by-end" s" ~ iterate 2~  simp" steps -> true }T
T{ s" by-split <;> by-simp <;> h by-exact" s" ~ split <;> simp <;> exact h" steps -> true }T
T{ s" by-split <;>[ by-skip by-simp <;> by-rfl h by-exact ] <;> by-rfl by-skip" s" ~ split <;> [~  skip ;~  simp <;> rfl ;~  exact h ] <;> rfl~ skip" steps -> true }T
T{ s" by-split <;>[ by-try by-skip by-end by-rfl ]" s" ~ split <;> [~  try~   skip ;~  rfl ]" steps -> true }T
T{ s" by-split <;> by-parens by-simp by-rfl by-end by-rfl"
   s" ~ split <;> (~  simp~  rfl )~ rfl" steps -> true }T
T{ s" by-case: a h1 => h1 by-exact by-end" s" ~ case a h1 =>~  exact h1" steps -> true }T
T{ s" by-next h1 _ => h1 by-exact by-end" s" ~ next h1 _ =>~  exact h1" steps -> true }T
T{ s" by by-simp by-end by-exact" s" ~ exact by~  simp" steps -> true }T
T{ s" by by-simp by-end double by-exact by-rfl"
   s" ~ exact double ( by simp )~ rfl" steps -> true }T
\ (A step alone stands behind its `by`; two, or one with lines of its own, on lines.)
T{ s" by by-simp by-rfl by-end double by-exact" s" ~ exact double ( by~  simp~  rfl )" steps -> true }T
T{ s" by { by-simp } by-end double by-exact" s" ~ exact double ( by~  ·~   simp )" steps -> true }T
T{ s" by by by-simp by-end double by-exact by-end double by-exact" s" ~ exact double ( by exact double ( by simp ) )" steps -> true }T
\ A step with settings takes a value, which stands behind them; with rules it takes none.
T{ s" a by-simp[ +b ]" s" ~ simp +b a" steps  s" a by-simp[ +b ] a by-exact" s" ~ simp +b a~ exact a" steps -> true true }T
T{ s" a a by-simp[ +b ]" s" this value is left over: a step takes one value" refused-with -> 0 true }T
T{ s" a by-simp[ ]" s" this value is left over: no word" refused-with -> 0 true }T
T{ s" a by-simp[ +b b ]" s" this value is left over: no word" refused-with -> 0 true }T
\ A pair that by-intro takes apart.
T{ s" by-intro[ tuple[ x y ] z ] x by-exact" s" ~ intro ( x , y ) z~ exact x" steps
   s" by-intro[ tuple[ << x _ >> y z ] ]" s" ~ intro ( ⟨ x , _ ⟩ , y , z )" steps -> true true }T
T{ s" by-intro[ tuple[ x" s" the text ends inside this pattern" refused-with nip -> true }T
\ (Behind the block that brought it, h1 is the library's again.)
T{ s" { by-intro: h1 h1 by-exact } a h1 by-exact"
   s" ~ ·~  intro h1~  exact h1~ exact h1 a" steps -> true }T

\ ---- Alternatives.
T{ s" n by-induction-with | zero => by-rfl | succ h1 _ => by-simp h1 by-exact by-end by-rfl"
   s" ~ induction n with~  | zero =>~   rfl~  | succ h1 _ =>~   simp~   exact h1~ rfl"
   steps -> true }T
T{ s" n by-induction-with using: r generalizing[ a b ] | @z => by-rfl by-end"
   s" ~ induction n using r generalizing a b with~  | @z =>~   rfl" steps -> true }T
T{ s" h by-cases-with | inl h | inr h => by-rfl by-end"
   s" ~ cases h with~  | inl h | inr h =>~   rfl" steps -> true }T
T{ s" n by-induction using: r" s" ~ induction n using r" steps -> true }T

\ ---- have and such, chains.
T{ s" a a = h by-have: h1 h1 by-exact" s" ~ have h1 : a = a := h~ exact h1" steps -> true }T
T{ s" a a = h by-have: _ h by-have h by-have:= k a by-let:= _"
   s" ~ have : a = a := h~ have := h~ have k := h~ let := a" steps -> true }T
T{ s" a h by-haveI: _ a h by-let: x a h by-letI: y a h by-replace: h h by-replace:= h"
   s" ~ haveI : a := h~ let x : a := h~ letI y : a := h~ replace h : a := h~ replace h := h" steps -> true }T
T{ s" a a = by-cases: h1 h1 by-exact" s" ~ by_cases h1 : a = a~ exact h1" steps -> true }T
T{ s" by-fact h1 a explicit: x x x = := by by-rfl end h1 h1 by-exact"
   s" ~ have h1 ( x : a ) : x = x := by~  rfl~ exact h1" steps -> true }T
T{ s" by-fact _ := h end _ by-rfl" s" ~ have := h~ rfl" steps -> true }T
T{ s" by-calc[ a b = h _ c = ' k ]" s" ~ calc~  a = b := h~  _ = c := k" steps -> true }T
T{ s" calc[ a b = h ] by-exact" s" ~ exact calc~  a = b := h" steps -> true }T
T{ s" << ?: left ?_ >> by-refine" s" ~ refine ⟨ ?left , ?_ ⟩" steps -> true }T

\ ---- Lean's own steps: one line, and a block that stands where its lines stand.
T{ s" by-lean[ skip ]lean by-rfl" s" ~ skip~  ~ rfl" steps -> true }T
: two-lines ( -- c-addr u ) s\" by-rfl\n   by-lean[\n     conv =>\n       skip\n   ]lean by-rfl" ;
T{ two-lines s" ~     rfl~     conv =>~       skip~      ~     rfl" steps -> true }T

\ ---- Refusals: the text, and the place in the steps.
T{ s" by-" s" no name of a step stands behind by-" refused-with -> 0 true }T
T{ s" by--only" s" no name of a step stands behind by-" refused-with -> 0 true }T
T{ s" by-a)b" s" no name of a step stands behind by-" refused-with -> 0 true }T
T{ s" a b by-exact" s" this value is left over: a step takes one value" refused-with -> 0 true }T
T{ s" by-simpa-using" s" a value is missing: 'by-simpa-using' takes 1" refused-with -> 0 true }T
T{ s" by-ext-using: x" s" no value is behind this word" refused-with -> 0 true }T
T{ s" a by-intro: x" s" this value is left over: no word" refused-with -> 0 true }T
T{ s" a by-simp[ b ]" s" this value is left over" refused-with -> 0 true }T
T{ s" by-simpa-using[ b ]" s" one value stands before a step with using" refused-with -> 18 true }T
T{ s" a at[ h ]" s" this value is left over" refused-with -> 0 true }T
T{ s" at[ h ]" s" no step stands before this word" refused-with -> 0 true }T
T{ s" by-simp at[ + ]" s" a name must stand here" refused-with -> 12 true }T
T{ s" <;>[ by-simp ]" s" no step stands before <;>" refused-with -> 0 true }T
T{ s" by-simp <;>[ h ]" s" this value is left over: no word behind it takes it" refused-with nip -> true }T
T{ s" by-simp <;>[ by-rfl <;> ]" s" no step stands behind <;>" refused-with nip -> true }T
T{ s" <;> by-simp" s" no step stands before <;>" refused-with -> 0 true }T
T{ s" by-simp <;>" s" no step stands behind <;>" refused-with -> 12 true }T
T{ s" by-simp <;> <;>" s" no step stands before <;>" refused-with -> 12 true }T
T{ s" by-simp }" s" what is open here is not closed by this word" refused-with -> 8 true }T
T{ s" { by-simp by-end" s" what is open here is not closed by this word" refused-with -> 10 true }T
T{ s" a" s" this value is left over: no word" refused-with -> 0 true }T
T{ s" by-rcases[ a ]" s" a value is missing" refused-with -> 0 true }T
T{ s" h by-rcases[ a b ]" s" one pattern stands here, up to ']'" refused-with -> 15 true }T
T{ s" h by-rcases[ a | ]" s" a name must stand here" refused-with -> 17 true }T
T{ s" h by-rcases[ << a ]" s" a name must stand here" refused-with -> 18 true }T
T{ s" | a =>" s" no alternatives are open here" refused-with -> 0 true }T
T{ s" h by-cases-with | a x => ?_ | b => ?_ by-end by-rfl" s" ~ cases h with~  | a x => ?_~  | b => ?_~ rfl" steps -> true }T
T{ s" h by-cases-with | a => ?_ by-exact by-end" s" ~ cases h with~  | a =>~   exact ?_" steps -> true }T
T{ s" h by-cases-with | a => b by-end" s" this value is left over" refused-with nip -> true }T
T{ s" by-replace h a explicit: x a := x end h" s" ~ replace h ( x : a ) : a := x" steps -> true }T
T{ s" a h x $ by-induction using: P a b by-cases-with | c d => by-rfl by-end h by-cases" s" ~ induction a , h x using P~ cases a , b with~  | c d =>~   rfl~ cases h" steps -> true }T
T{ s" by-induction" s" a value is missing" refused-with -> 0 true }T
T{ s" h by-cases-with by-end" s" no alternative stands here" refused-with -> 16 true }T
T{ s" h by-cases-with by-simp" s" a step stands in a block" refused-with -> 16 true }T
T{ s" by-calc[ a _ c = ' k ]" s" ~ calc~  a~  _ = c := k" steps -> true }T
T{ s" by-calc[ a ]" s" a chain has a relation and its proof" refused-with -> 11 true }T
T{ s" by-calc[ ]" s" a chain has a relation and its proof" refused-with -> 9 true }T
T{ s" by-fact h1 a end h1" s" ':=' and a value are missing before 'end'" refused-with -> 13 true }T
T{ s" by-fact h1 a a := a end h1" s" this value is left over: one statement" refused-with -> 11 true }T
T{ s" by-fact h1 := a a end h1" s" this value is left over: one value" refused-with -> 14 true }T
T{ s" by-fact h1 := end h1" s" a value is missing" refused-with -> 14 true }T
T{ s" by-fact h1 := a end h2" s" this must be 'h1', the name of the fact" refused-with -> 20 true }T
T{ s" a by-have: x" s" a value is missing" refused-with -> 2 true }T
T{ s" a b a by-have: x" s" this value is left over: a type and a value" refused-with -> 0 true }T
T{ s" + by-simp" s" '+' is no word" refused-with -> 0 true }T
T{ s" +contextual" s" '+contextual' is no word" refused-with -> 0 true }T
\ Outside a proof.
: alone ( c-addr u c-addr2 u2 -- flag )
  2>r result text-refused = made made# @ 2r@ nip min 2r> is= and ;
T{ s" by-simp" s" a command begins with a word" alone -> true }T
T{ s" theorem t by-simp" s" a step stands in a block" alone -> true }T
T{ s" theorem t by-end" s" no block is open here" alone -> true }T
T{ s" theorem t {" s" a step stands in a block" alone -> true }T
T{ s" theorem t ]" result -> text-refused }T
\ After a refusal inside a fact reading goes on behind the end of the theorem.
: after-refusal ( -- c-addr u ) s" theorem t := by by-fact h a a := a end h by-rfl end t def u := a end u" ;
T{ after-refusal 0 command-read  after-refusal read-to command-read  command-text s" def u := a" is=
   -> text-refused text-command true }T

\ ---- match, first, conv, lift, wlog, by_contra!, ext and settings (blocks.fs).
T{ s" x h by-match-with | 0 _ => by-rfl | n h | 2 _ => by-simp h by-exact by-end" s" ~ match x , h with~  | 0 , _ =>~   rfl~  | n , h | 2 , _ =>~   simp~   exact h" steps
   s" x equation: h by-match-with | 0 => by-rfl by-end by-rfl" s" ~ match h : x with~  | 0 =>~   rfl~ rfl" steps
   s" x by-match-with | 0 => { by-rfl } | 1 => h by-cases-with | c => by-rfl by-end by-end" s" ~ match x with~  | 0 =>~   ·~    rfl~  | 1 =>~   cases h with~    | c =>~     rfl" steps -> true true true }T
T{ s" by-first | by-rfl | by-simp by-rfl by-end" s" ~ first~  |~   rfl~  |~   simp~   rfl" steps -> true }T
T{ s" by-conv-rhs by-rw[ a ] 1 by-arg by-enter[ 1 x 2 ] by-end" s" ~ conv_rhs =>~  rw [ a ]~  arg 1~  enter [ 1 , x , 2 ]" steps
   s" by-conv-lhs-at: h by-rfl by-end" s" ~ conv_lhs at h =>~  rfl" steps
   s" x by-conv-in by-rfl by-end" s" ~ conv in x =>~  rfl" steps -> true true true }T
T{ s" n a by-lift with[ m hm ] n a h by-lift-using" s" ~ lift n to a with m hm~ lift n to a using h" steps -> true }T
T{ s" 1 by-ext by-ext" s" ~ ext : 1~ ext" steps -> true }T
T{ s" 1 by-ext: x by-ext: y 2 by-ext[ x y ]" s" ~ ext x : 1~ ext y~ ext x y : 2" steps -> true }T
T{ s" a by-by-contra!: h by-by-contra: h by-by-contra![ << a b >> ]" s" ~ by_contra! h : a~ by_contra h~ by_contra! ⟨ a , b ⟩" steps -> true }T
T{ s" a by-wlog: h generalizing[ x ] with[ H ]" s" ~ wlog h : a generalizing x with H" steps
   s" a by-wlog!: h" s" ~ wlog! h : a" steps -> true true }T
T{ s" by-simp-only[ +zeta 100 setting: maxSteps disch[ by-rfl by-simp ] a ]" s" ~ simp +zeta ( maxSteps := 100 ) ( disch :=~  rfl~  simp ) only [ a ]" steps
   s" by-simp[ 100 setting: maxSteps ]" s" ~ simp ( maxSteps := 100 )" steps -> true true }T
T{ s" h by-rcases[ ( a | b ) | << c ( d | e ) >> ]" s" ~ rcases h with ( a | b ) | ⟨ c , ( d | e ) ⟩" steps -> true }T
T{ s" x by-clear-except[ a b ] by-clear-except[ ]" s" this value is left over" refused-with -> 0 true }T
T{ s" by-clear-except[ a b ] by-clear-except[ ]" s" ~ clear * - a b~ clear * -" steps -> true }T
T{ s" by-match-with | 0 => by-end" s" a value to match is missing" refused-with -> 0 true }T
T{ s" x by-match-with by-end" s" no alternative stands here" refused-with -> 16 true }T
T{ s" x by-match-with | => by-rfl by-end" s" a pattern is missing" refused-with -> 18 true }T
T{ s" x by-match-with | 0 by-end" s" this value is left over" refused-with -> 18 true }T
T{ s" by-first by-rfl by-end" s" a step stands in a block" refused-with -> 9 true }T
T{ s" by-first by-end" s" no alternative stands here" refused-with -> 9 true }T
T{ s" h by-conv by-end" s" this value is left over" refused-with -> 0 true }T
T{ s" by-conv-in by-end" s" a value is missing" refused-with -> 0 true }T
T{ s" n by-lift" s" a value is missing: 'by-lift' takes 2" refused-with -> 2 true }T
T{ s" a n x by-lift" s" this value is left over: what is lifted" refused-with -> 0 true }T
T{ s" 1 2 by-ext: x" s" this value is left over: one number" refused-with -> 0 true }T
T{ s" 100 setting: maxSteps" s" a setting stands in the list of a step" refused-with -> 4 true }T
T{ s" by-simp[ discharger[ by-rfl ] a ]" s" ~ simp ( discharger :=~  rfl ) [ a ]" steps -> true }T
T{ s" disch[ by-rfl ]" s" a setting stands in the list of a step" refused-with -> 0 true }T
T{ s" by-simp[ disch[ by-rfl by-end ]" s" what is open here is not closed by this word" refused-with -> 23 true }T
T{ s" h by-rcases[ ( a | b ]" s" ')' stands behind these patterns" refused-with -> 21 true }T
T{ s" h by-rcases[ ( ]" s" a name must stand here" refused-with -> 15 true }T

T{ s" h by-induction-with | mk x by-end x by-exact" s" ~ induction h with~  | mk x~ exact x" steps
   s" h by-cases-with | zero => by-rfl | succ double by-end double by-exact" s" ~ cases h with~  | zero =>~   rfl~  | succ double~ exact double" steps -> true true }T
T{ s" by-next x by-end" s" '=>' stands behind these names" refused-with -> 10 true }T
T{ s" by-def g a explicit: x a := x double end g by-simp[ ' g ]" s" ~ let g ( x : a ) : a := double x~ simp [ g ]" steps -> true }T
T{ s" by-def g a := a end f" s" this must be 'g'" refused-with -> 20 true }T
T{ s" by-simp[ ' a ↓ h <- ↑ ]" s" ~ simp [ ↓ a , ↑ ← h ]" steps -> true }T
T{ s" by-with-reducible by-rfl by-end by-repeat' by-simp by-end" s" ~ with_reducible~  rfl~ repeat'~  simp" steps -> true }T
\ let and have: behind a value that ends with steps the rest begins a line.
T{ s" a by by-rfl by-end have: h h in by-exact" s" ~ exact~  have h : a := by~   rfl~  h" steps
   s" a have:= h h in by-exact" s" ~ exact have h := a ; h" steps -> true true }T

\ ---- A text cut at every place never ends otherwise than with one of the three answers.
: cut-anywhere ( c-addr u -- flag )
  true -rot 0 ?do dup i 0 command-read text-ended text-refused 1+ within rot and swap loop drop ;
T{ s" theorem t 0 0 = := by h by-rcases[ << a b >> | c ] n by-induction-with | z => { by-simp[ +x ' a ] } by-end end t"
   cut-anywhere -> true }T
T{ s" theorem t 0 0 = := by x h by-match-with | 0 ( a | b ) => by-first | by-conv-at: h by-rfl by-end | by-simp[ 1 setting: m disch[ by-rfl ] ' a ] by-end by-end end t"
   cut-anywhere -> true }T
T{ depth base @ -> 0 decimal 10 }T
pieces-free
order-
\ ---- How grind uses a rule: the mark stands behind it.
T{ s" by-grind[ ' a [=] ' b [→] -' c ]" s" ~ grind [ = a , → b , - c ]" steps
   s" by-grind-only[ ' a [←=] ' b [cases] ]" s" ~ grind only [ ←= a , cases b ]" steps -> true true }T
T{ s" by-grind[ [=] ]" s" a value is missing: '[=]' takes 1" refused-with nip -> true }T
\ aesop's names in brackets, one or more; another rule behind them.
T{ s" by-aesop add[ simp [ a ] safe forward [ b c ] norm d ]" s" ~ aesop ( add simp [ a ] , safe forward [ b , c ] , norm d )" steps -> true }T
T{ s" by-aesop add[ simp [ ] ]" s" a name must stand between the brackets" refused-with nip -> true }T
T{ s" by-aesop add[ simp [ 5 ] ]" s" a name must stand here" refused-with nip -> true }T
T{ s" by-aesop add[ [ a ] ]" s" ~ aesop ( add [ a ] )" steps -> true }T

\ ---- by-if: and by-if.
T{ s" a by-if: h { h by-exact } else { h by-simpa-using by-rfl } by-rfl" s" ~ if h : a then~  exact h else~  simpa using h~  rfl~ rfl" steps -> true }T
T{ s" a by-if { by-rfl } else { a by-if: _ { by-simp } else { by-rfl } }" s" ~ if a then~  rfl else~  if _ : a then~   simp else~   rfl" steps -> true }T
\ (The name ends with the second block: behind it double is the function again.)
T{ s" a by-if: double { double by-exact } else { double by-exact } a double by-exact"
   s" ~ if double : a then~  exact double else~  exact double~ exact double a" steps -> true }T
T{ s" by-if: h { by-rfl } else { by-rfl }" s" a value is missing: 'by-if:' takes 1" refused-with -> 0 true }T
T{ s" by-if { by-rfl } else { by-rfl }" s" a value is missing: 'by-if' takes 1" refused-with -> 0 true }T
T{ s" a b by-if { by-rfl } else { by-rfl }" s" this value is left over: a step takes one value" refused-with -> 0 true }T
T{ s" a by-if: 1 {" s" a name must stand here" refused-with nip -> true }T
T{ s" a by-if by-rfl" s" '{' and steps stand behind this word" refused-with nip -> true }T
T{ s" a by-if { by-rfl } by-rfl" s" 'else { ... }' stands behind these steps" refused-with nip -> true }T
T{ s" a by-if { by-rfl } else by-rfl" s" '{' and steps stand behind this word" refused-with nip -> true }T
T{ s" a by-if { by-rfl by-end" s" what is open here is not closed by this word" refused-with nip -> true }T
T{ s" a by-if { a } else { by-rfl }" s" this value is left over: no word behind it takes it" refused-with nip -> true }T

\ ---- @<< a b >>
T{ s" a by-rcases[ @<< a << b c >> >> ] by-rintro[ b @<< a >> ]" s" ~ rcases a with @⟨ a , ⟨ b , c ⟩ ⟩~ rintro b @⟨ a ⟩" steps -> true }T

\ ---- A mark of a rule anywhere but in the list of a step that has it: refused, each of them.
: mark-refused? ( c-addr u -- flag )
  s" a mark of a rule stands in the list of a step that has it" refused-with nip ;
: mark-in? ( mark-addr mark-u before-addr before-u after-addr after-u -- flag )
  {: m n b v a u :}
  b pad v move  m pad v + n move  a pad v n + + u move  pad v n + u + mark-refused? ;
: mark-everywhere? ( c-addr u -- flag )   \ as a step's value, in brackets, in another list
  2dup s" a " s"  by-exact" mark-in? >r
  2dup s" [ a " s"  ] by-exact" mark-in? >r
  2dup s" a by-simp-all " s"  by-exact" mark-in? >r
  s" by-rw[ a " s"  ]" mark-in? r> and r> and r> and ;
: marks-everywhere? ( -- flag )
  true
  s" [=]" mark-everywhere? and    s" [=_]" mark-everywhere? and  s" [_=_]" mark-everywhere? and
  s" [→]" mark-everywhere? and    s" [←]" mark-everywhere? and   s" [←=]" mark-everywhere? and
  s" [⇒]" mark-everywhere? and    s" [⇐]" mark-everywhere? and   s" [.]" mark-everywhere? and
  s" [·]" mark-everywhere? and    s" [usr]" mark-everywhere? and s" [cases]" mark-everywhere? and
  s" [intro]" mark-everywhere? and  s" [ext]" mark-everywhere? and  s" [inj]" mark-everywhere? and
  s" ↑" mark-everywhere? and      s" ↓" mark-everywhere? and     s" -' a" mark-everywhere? and ;
T{ marks-everywhere? -> true }T
T{ s" a <- by-exact" mark-refused?  s" '* by-exact" mark-refused?  s" [ '* ] by-exact" mark-refused? -> true true true }T
T{ s" by-simp[ ' a [=] ]" mark-refused?  s" by-grind[ ' a ↑ ]" mark-refused?  s" by-rw[ -' a ]" mark-refused? -> true true true }T
\ Those that have them: simp's family, grind, aesop's neighbours.
T{ s" by-simp-rw[ ' a ↓ ] by-norm-num[ ' a ↑ -' a ] by-dsimp[ -' a ] by-solve-by-elim[ -' a ]"
   s" ~ simp_rw [ ↓ a ]~ norm_num [ ↑ a , - a ]~ dsimp [ - a ]~ solve_by_elim [ - a ]" steps -> true }T
T{ s" by-push-cast[ ' a ↓ -' a ] by-field[ ' a ↑ ] by-apply-rules[ -' a ]"
   s" ~ push_cast [ ↓ a , - a ]~ field [ ↑ a ]~ apply_rules [ - a ]" steps -> true }T
\ A mark belongs to a whole rule: inside a value of the list it is refused too, in a setting, and in
\ a value that is a rule with a mark; a list of its own in there is its own.
: inside-refused? ( c-addr u -- flag )
  s" a mark stands behind a whole rule of the list, not inside a value" refused-with nip ;
T{ s" by-simp[ ' double a ↑ $ ]" inside-refused?       s" by-grind[ ' a a [usr] $ ]" inside-refused?
   s" by-simp[ ' double -' a $ ]" inside-refused?      s" by-simp[ a <- a = ]" inside-refused?
   s" by-simp[ ' double '* $ ]" inside-refused?        s" by-simp[ ' double a ↑ $ ↓ ]" inside-refused?
   s" by-simp[ a ↑ setting: m ]" inside-refused?       s" by-simp[ setting: m ]" s" a value is missing" refused-with nip
   -> true true true true true true true true }T
\ One mark for a rule, but ↓ or ↑ behind <-.
: second-refused? ( c-addr u -- flag ) s" this rule has a mark already" refused-with nip ;
T{ s" by-simp[ ' a ↑ ↑ ]" second-refused?    s" by-simp[ ' a ↑ ↓ ]" second-refused?   s" by-simp[ ' a ↓ <- ]" second-refused?
   s" by-simp[ ' a <- <- ]" second-refused?  s" by-simp[ -' a ↑ ]" second-refused?    s" by-simp[ '* ↓ ]" second-refused?
   s" by-simp[ ' a <- ↓ ↑ ]" second-refused?  s" by-grind[ ' a [usr] [=] ]" second-refused?  s" by-grind[ ' a <- [=] ]" second-refused?
   s" by-grind[ ' a [=] <- ]" second-refused?  s" by-rw[ '* <- ]" second-refused?
   -> true true true true true true true true true true true }T
T{ s" by-simp[ ↑ ]" s" a value is missing" refused-with nip   s" by-rw[ <- ]" s" a value is missing" refused-with nip -> true true }T
T{ s" by-simp[ ' double a $ ↑ by by-simp[ ' a <- ↓ ] by-end '* ]"
   s" ~ simp [ ↑ double a , by~  simp [ ↓ ← a ] , * ]" steps -> true }T
T{ s" by-exact add[ simp a ]" s" rules like these stand behind by-aesop" refused-with nip
   s" by-simp erase[ simp a ]" s" rules like these stand behind by-aesop" refused-with nip
   s" by-aesop? add[ simp a ]" s" ~ aesop? ( add simp a )" steps -> true true true }T

\ Behind <;> they go to the last step of the chain, twice too.
T{ s" by-rfl <;> by-aesop add[ simp a ] erase[ simp b ]" s" ~ rfl <;> aesop ( add simp a ) ( erase simp b )" steps
   s" by-rfl <;> by-simp <;> by-aesop add[ simp a ]" s" ~ rfl <;> simp <;> aesop ( add simp a )" steps -> true true }T
T{ s" by-aesop <;> by-simp add[ simp a ]" s" rules like these stand behind by-aesop" refused-with nip
   s" by-rfl <;>[ by-aesop ] add[ simp a ]" s" rules like these stand behind by-aesop" refused-with nip -> true true }T
T{ s" by-aesop <;> add[ simp a ]" s" no step stands before this word" refused-with nip
   s" by-rfl <;> at[ a ]" s" no step stands before this word" refused-with nip -> true true }T
T{ s" by-rfl <;> by-grind[ ' a [=] ] <;> by-simp[ ' a ↓ ]" s" ~ rfl <;> grind [ = a ] <;> simp [ ↓ a ]" steps -> true }T

\ ---- A step that ends with steps: nothing goes to the last of them without parentheses.
: step-refused? ( c-addr u -- flag )
  s" the step before this word ends with steps, whose last one would take it:" refused-with nip ;
T{ s" a by-if { by-rfl } else { by-skip } <;> by-simp" step-refused?
   s" by-try by-skip by-end <;> by-simp" step-refused?
   s" by-first | by-skip | by-rfl by-end <;>[ by-simp ]" step-refused?
   s" h by-cases-with | a => by-rfl by-end <;> by-simp" step-refused?
   s" by-next a => by-rfl by-end <;> by-simp" step-refused?
   s" by by-rfl by-end by-exact <;> by-simp" step-refused?
   s" by-try by-simp by-end at[ a ]" step-refused?
   s" by-try by-simp by-end a by-using" step-refused? -> true true true true true true true true }T
T{ s" by-parens a by-if { by-rfl } else { by-skip } by-end <;> by-simp"
   s" ~ (~  if a then~   rfl else~   skip ) <;> simp" steps -> true }T
T{ s" by by-rfl by-end by-exact <;> by-simp" step-refused?
   s" by by-rfl by-end a by-convert-using by-skip" s" ~ convert ( by rfl ) using a~ skip" steps -> true true }T

\ ---- A block without steps: Lean would give it the step behind it.
: empty-refused? ( c-addr u -- flag ) s" steps are missing before this word" refused-with nip ;
T{ s" a by-if { } else { by-rfl } by-skip" empty-refused?
   s" a by-if { by-rfl } else { } by-skip" empty-refused?
   s" by-try by-end by-rfl" empty-refused?
   s" by by-end by-exact" empty-refused?
   s" h by-cases-with | a => | b => by-rfl by-end" empty-refused? -> true true true true true }T
.( tests/text/steps.fs: all tests passed) cr bye
