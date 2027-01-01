\ Unit tests of src/text/step-words.fs: the steps of a proof, from Lean's trees written as text
\ (trees.fs), as words. That Lean reads the words back as the same tree is tested by tests/elab/
\ elab_text.py, and by the converter itself on every command.
include ./trees.fs

\ ---- A proof: items is what stands in its block, steps with 'nl or '; between them.
: proof-of ( items-addr items-u -- c-addr u )
  0 buffer# !  s" declaration[ declModifiers[ ] example[ 'example optDeclSig[ null[ ] null[ typeSpec[ ': p ] ] ] declValSimple[ ': byTactic[ 'by tacticSeq[ tacticSeq1Indented[ null[ " buffer+
  buffer+  s"  ] ] ] ] suffix[ ] null[ ] ] ] ]" buffer+  buffer buffer# @ ;
\ Its lines between `:= by` and `end example`, a ~ for each line end.
: before$ ( -- c-addr u ) s\" example\n  p\n:= by\n" ;
: after$ ( -- c-addr u ) s\" \nend example" ;
create lines 4000 allot
: tildes ( c-addr u -- c-addr' u )
  tuck lines swap move  lines over bounds ?do i c@ 10 = if [char] ~ i c! then loop  lines swap ;
: steps ( items-addr items-u c-addr u -- flag )
  2>r proof-of written 0= if 2drop 2r> 2drop false exit then
  before$ nip /string after$ nip - tildes 2dup 2r> is= dup 0= if >r cr type r> else nip nip then ;
' takes-double is takes-of

\ ---- By their parts: a word, a value, a value behind `using`, a list, settings, a place.
: simp-list ( -- c-addr u ) s" null[ '[ null[ simpLemma[ null[ ] null[ ] two ] ', simpLemma[ null[ ] null[ '← ] x ] ', simpErase[ '- y ] ', simpStar[ '* ] ] '] ]" ;
T{ s" tacticRfl[ 'rfl ]" s"   by-rfl" steps -> true }T
T{ s" tacticRfl[ 'rfl ] null[ ] split[ 'split null[ ] null[ ] ] '; infer[ 'infer_instance ]" s"   by-rfl~  by-split~  by-infer-instance" steps -> true }T
T{ s" exact[ 'exact app[ one null[ x ] ] ]" s"   x one by-exact" steps -> true }T
T{ s" simp[ 'simp optConfig[ null[ ] ] null[ ] null[ 'only ] null[ '[ null[ simpLemma[ null[ ] null[ ] two ] ', simpLemma[ null[ ] null[ '← ] x ] ', simpErase[ '- y ] ', simpStar[ '* ] ] '] ] null[ location[ 'at locationHyp[ null[ h ] locationType[ patternIgnore[ '⊢ ] ] ] ] ] ]"
   s"   by-simp-only[ ' two ' x <- -' y '* ] at[ h ⊢ ]" steps -> true }T
T{ s" simp[ 'simp optConfig[ null[ configItem[ posConfigItem[ '+ ~contextual ] ] ] ] null[ ] null[ ] null[ ] null[ location[ 'at locationWildcard[ '* ] ] ] ]"
   s"   by-simp[ +contextual ] at[ * ]" steps -> true }T
T{ s" simpa[ 'simpa null[ ] null[ ] simpaArgsRest[ optConfig[ null[ ] ] null[ ] null[ 'only ] null[ simpArgs[ '[ null[ simpLemma[ null[ ] null[ ] x ] ] '] ] ] null[ 'using y ] ] ]"
   s"   y by-simpa-only-using[ ' x ]" steps -> true }T
T{ s" rwSeq[ 'rw optConfig[ null[ ] ] rwRuleSeq[ '[ null[ rwRule[ null[ ] app[ one null[ x ] ] ] ', rwRule[ null[ '← ] none ] ] '] ] null[ ] ]"
   s"   by-rw[ x one ' none <- ]" steps -> true }T
T{ s" grind[ 'grind null[ '[ null[ grindParam[ grindLemma[ null[ ] x ] ] ', grindParam[ grindLemma[ null[ grindMod[ '→ ] ] y ] ] ', grindParam[ k[ 'z ] ] ] '] ] null[ ] ]"
   s"   by-grind[ ' x ' y [→] lean[ z ]lean ]" steps -> true }T
\ grind's marks and an erased rule; a mark of two words has none here, nor the least rule, !f.
T{ s" grind[ 'grind null[ '[ null[ grindParam[ grindLemma[ null[ grindMod[ '= '~_ ] ] app[ f null[ x ] ] ] ] ', grindParam[ grindErase[ '- y ] ] ] '] ] null[ ] ]"
   s"   by-grind[ f x $ [=_] -' y ]" steps -> true }T
T{ s" grind[ 'grind null[ '[ null[ grindParam[ grindLemma[ null[ grindMod[ 'cases 'eager ] ] x ] ] ', grindParam[ grindLemmaMin[ '! null[ ] y ] ] ] '] ] null[ ] ]"
   s"   by-grind[ lean[ cases eager x ]lean lean[ ! y ]lean ]" steps -> true }T
\ if as a step, with a name and without; a hole for the steps has no words.
T{ s" tacDepIfThenElse[ 'if binderIdent[ y ] ': x 'then tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact y ] ] ] ] 'else tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] null[ ] tacticB[ 'b ] ] ] ] ] 'nl exact[ 'exact two ]"
   s"   x by-if: y { y by-exact } else {~    by-a~    by-b~  }~  ' two by-exact" steps -> true }T
T{ s" tacDepIfThenElse[ 'if binderIdent[ hole[ '_ ] ] ': x 'then tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] ] ] ] 'else tacticSeq[ tacticSeq1Indented[ null[ tacticB[ 'b ] ] ] ] ]"
   s"   x by-if: _ { by-a } else { by-b }" steps -> true }T
T{ s" tacIfThenElse[ 'if x 'then tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] ] ] ] 'else tacticSeq[ tacticSeq1Indented[ null[ tacticB[ 'b ] ] ] ] ]"
   s"   x by-if { by-a } else { by-b }" steps
   s" tacIfThenElse[ 'if x 'then tacticSeq[ tacticSeq1Indented[ null[ tacticA[ 'a ] ] ] ] 'else syntheticHole[ '? '_ ] ]"
   s"   by-lean[ if x then a else ? _ ]lean" steps -> true true }T
\ (The name of one is none behind it.)
T{ s" tacDepIfThenElse[ 'if binderIdent[ two ] ': x 'then tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact two ] ] ] ] 'else tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact two ] ] ] ] ] 'nl exact[ 'exact two ]"
   s"   x by-if: two { two by-exact } else { two by-exact }~  ' two by-exact" steps -> true }T
\ @⟨a, b⟩ of rcases; an @ before a name has no words.
T{ s" rintro[ 'rintro null[ one[ rcasesPat.explicit[ '@ tuple[ '⟨ null[ rcasesPat.one[ a ] ', rcasesPat.one[ b ] ] '⟩ ] ] ] ] null[ ] ]"
   s"   by-rintro[ @<< a b >> ]" steps
   s" rintro[ 'rintro null[ one[ rcasesPat.explicit[ '@ rcasesPat.one[ a ] ] ] ] null[ ] ]" s"   by-lean[ rintro @ a ]lean" steps -> true true }T
T{ s" applyRules[ 'apply_rules args[ '[ null[ arg[ x ] ', arg[ erase[ '- y ] ] ', arg[ star[ '* ] ] ', arg[ app[ f null[ x ] ] ] ] '] ] ]"
   s"   by-apply-rules[ ' x -' y '* f x $ ]" steps -> true }T
T{ s" order[ 'order orderArgs[ null[ ] null[ ] ] ] 'nl order[ 'order orderArgs[ null[ 'only ] null[ '[ null[ x ] '] ] ] ]"
   s"   by-order~  by-order-only[ ' x ]" steps -> true }T
T{ s" rwaAt[ 'rwa rwRuleSeq[ '[ null[ rwRule[ null[ ] x ] ] '] ] 'at h ]" s"   by-rwa[ ' x ] at[ h ]" steps -> true }T
T{ s" simp[ 'simp null[ '[ null[ simpLemma[ null[ simpPre[ '↓ ] ] null[ ] x ] ] '] ] ]" s"   by-simp[ ' x ↓ ]" steps -> true }T
\ What no word can say is one Lean text: another word in it, two values, a value and `using`.
T{ s" k[ 'injection x null[ 'with null[ a ] ] ]" s"   x by-injection with[ a ]" steps -> true }T
\ `using` behind `with` in Lean stands last here too, and `using` before it does not.
T{ s" k[ 'f null[ '[ null[ x ] '] ] null[ 'with null[ a ] ] null[ 'using app[ g null[ a ] ] ] ]" s"   by-f[ ' x ] with[ a ] g a $ by-using" steps
   s" k[ 'f x null[ 'using y ] null[ 'with null[ a ] ] ]" s"   x y by-f-using with[ a ]" steps -> true true }T
T{ s" k[ 'convert x y ]" s"   by-lean[ convert x y ]lean" steps -> true }T
T{ s" k[ 'convert x null[ 'using y ] ]" s"   x y by-convert-using" steps -> true }T
T{ s" k[ 'a-b ]" s"   by-lean[ a-b ]lean" steps  s" k[ 'a_only ]" s"   by-lean[ a_only ]lean" steps
   s" k[ '? ]" s"   by-lean[ ? ]lean" steps -> true true true }T
\ (A step that is no node of Lean's tree: all of the proof stays Lean's.)
T{ s" x" proof-of s\" example\n  p\n:= lean[ by x ]lean\nend example" becomes -> true }T
T{ s" simp[ 'simp optConfig[ null[ configItem[ valConfigItem[ '( x ':= y ') ] ] ] ] ]" s"   by-simp[ y setting: x ]" steps -> true }T
T{ s" simp[ 'simp null[ location[ 'at locationHyp[ null[ app[ f null[ x ] ] ] null[ ] ] ] ] ]" s"   by-lean[ simp at f x ]lean" steps -> true }T
T{ s" simp[ 'simp null[ '[ null[ simpErase[ '- app[ f null[ x ] ] ] ] '] ] ]" s"   by-simp[ lean[ - f x ]lean ]" steps -> true }T

\ ---- Names and patterns; behind the step they are the proof's own.
T{ s" unfold[ 'unfold null[ one x ] null[ location[ 'at locationHyp[ null[ h ] null[ ] ] ] ] ]" s"   by-unfold[ one x ] at[ h ]" steps -> true }T
T{ s" subst[ 'subst null[ x ] ] 'nl subst[ 'subst null[ x y ] ]" s"   x by-subst~  by-subst[ x y ]" steps -> true }T
T{ s" clear[ 'clear null[ x k[ y ] ] ]" s"   by-lean[ clear x y ]lean" steps -> true }T
T{ s" intro[ 'intro null[ ] ] 'nl intro[ 'intro null[ one ] ] 'nl exact[ 'exact one ]" s"   by-intro~  by-intro: one~  one by-exact" steps -> true }T
T{ s" intro[ 'intro null[ x hole[ '_ ] ] ]" s"   by-intro[ x _ ]" steps -> true }T
T{ s" intro[ 'intro null[ tuple[ '( null[ x ', null[ anonymousCtor[ '⟨ null[ y ', hole[ '_ ] ] '⟩ ] ', z ] ] ') ] h ] ]" s"   by-intro[ tuple[ x << y _ >> z ] h ]" steps -> true }T
T{ s" intro[ 'intro null[ app[ f null[ x ] ] ] ]" s"   by-lean[ intro f x ]lean" steps -> true }T
T{ s" ext[ 'ext null[ ] null[ ': num[ '1 ] ] ]" s"   1 by-ext" steps  s" ext[ 'ext null[ ] null[ ] ]" s"   by-ext" steps -> true true }T
T{ s" ext[ 'ext null[ one[ one[ x ] ] ] null[ ': num[ '1 ] ] ]" s"   1 by-ext: x" steps -> true }T
: pat ( -- c-addr u ) s" rintro[ 'rintro null[ one[ one[ x ] ] one[ clear[ '- ] ] one[ rcasesPat.paren[ '( rcasesPatLo[ rcasesPatMed[ null[ one[ a ] '| tuple[ '⟨ null[ rcasesPatLo[ rcasesPatMed[ null[ one[ rfl ] ] ] null[ ] ] ', rcasesPatLo[ rcasesPatMed[ null[ one[ b ] '| ignore[ '_ ] ] ] null[ ] ] ] '⟩ ] ] ] null[ ] ] ') ] ] ] null[ ] ]" ;
T{ pat s"   by-rintro[ x - a | << rfl b | _ >> ]" steps -> true }T
T{ s" rintro[ 'rintro null[ binder[ '( null[ x ] ': T ') ] ] null[ ] ]" s"   by-lean[ rintro ( x : T ) ]lean" steps -> true }T
\ Bars within bars have no words.
T{ s" rintro[ 'rintro null[ one[ rcasesPatMed[ null[ a '| rcasesPatMed[ null[ b '| c ] ] ] ] ] ] null[ ] ]" s"   by-rintro[ a | ( b | c ) ]" steps -> true }T
T{ s" rcases[ 'rcases null[ elimTarget[ null[ ] h ] ] null[ 'with rcasesPatLo[ rcasesPatMed[ null[ one[ a ] '| one[ one ] ] ] null[ ] ] ] ] 'nl exact[ 'exact one ]"
   s"   h by-rcases[ a | one ]~  one by-exact" steps -> true }T
T{ s" rcases[ 'rcases null[ elimTarget[ null[ binderIdent[ e ] ': ] h ] ] null[ 'with x ] ]" s"   h equation: e by-rcases[ x ]" steps
   s" rcases[ 'rcases null[ elimTarget[ null[ ] h ] ', elimTarget[ null[ ] k ] ] null[ 'with x ] ]" s"   h k by-rcases[ x ]" steps
   s" rcases[ 'rcases null[ elimTarget[ null[ ] h ] ', elimTarget[ null[ ] k ] ] null[ ] ]" s"   by-lean[ rcases h , k ]lean" steps
   s" rcases[ 'rcases null[ elimTarget[ null[ ] h ] ] null[ ] ]" s"   h by-rcases" steps -> true true true true }T
\ A pattern with its type.
T{ s" rcases[ 'rcases null[ elimTarget[ null[ ] h ] ] null[ 'with rcasesPatLo[ rcasesPatMed[ null[ one[ a ] '| rcasesPat.paren[ '( rcasesPatLo[ rcasesPatMed[ null[ one[ b ] ] ] null[ ': x ] ] ') ] ] ] null[ ] ] ] ]" s"   h by-rcases[ a | b of[ x ] ]" steps
   s" intro[ 'intro null[ typeAscription[ '( a ': null[ x ] ') ] ] ]" s"   by-intro[ a of[ x ] ]" steps
   s" rintro[ 'rintro null[ rintroPat.binder[ '( null[ one[ a ] ] null[ ': x ] ') ] ] null[ ] ]" s"   by-rintro[ a of[ x ] ]" steps
   s" rintro[ 'rintro null[ rintroPat.binder[ '( null[ one[ a ] one[ b ] ] null[ ': x ] ') ] ] null[ ] ]" s"   by-lean[ rintro ( a b : x ) ]lean" steps -> true true true true }T
T{ s" obtain[ 'obtain null[ rcasesPatMed[ null[ tuple[ '⟨ null[ rcasesPatLo[ rcasesPatMed[ null[ one[ a ] ] ] null[ ] ] ] '⟩ ] ] ] ] null[ ] null[ ': null[ h ] ] ]"
   s"   h by-obtain[ << a >> ]" steps -> true }T
T{ s" obtain[ 'obtain null[ a ] null[ ': T ] null[ ': null[ h ] ] ]" s"   T h by-obtain[ a ]" steps
   s" obtain[ 'obtain null[ a ] null[ ] null[ ] ]" s"   by-lean[ obtain a ]lean" steps -> true true }T

\ ---- Blocks: one short step stays in the line; names end with their block.
: seq ( c-addr u -- ) s" tacticSeq[ tacticSeq1Indented[ null[ " buffer+ buffer+ s"  ] ] ]" buffer+ ;
T{ s" cdot[ cdotTk[ '· ] tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ]" s"   { by-rfl }" steps -> true }T
T{ s" cdot[ cdotTk[ '· ] tacticSeq[ tacticSeq1Indented[ null[ intro[ 'intro null[ one ] ] 'nl exact[ 'exact one ] ] ] ] ] 'nl exact[ 'exact one ]"
   s"   {~    by-intro: one~    one by-exact~  }~  ' one by-exact" steps -> true }T
T{ s" allGoals[ 'all_goals tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ]" s"   by-all-goals by-rfl by-end" steps -> true }T
T{ s" allGoals[ 'all_goals tacticSeq[ tacticSeqBracketed[ '{ null[ x ] '} ] ] ]" s"   by-lean[ all_goals { x } ]lean" steps -> true }T
T{ s" tactic_<;>_[ split[ 'split ] '<;> paren[ '( tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ') ] ]" s"   by-split <;> by-parens by-rfl by-end" steps -> true }T
\ aesop's rules. Not a list in a rule's place, no name, an option.
: aesop-with ( c-addr u -- c-addr' u' )   \ the tree of aesop with these rules added
  s" aesopTactic[ 'aesop null[ tactic_clause(Add_)[ '( 'add null[ " msg-new -rot msg+ s"  ] ') ] ] ]" msg+ string-text ;
T{ s" rule[ f[ p[ 'safe ] ] rule[ f[ b[ 'apply ] ] rule[ i[ a ] ] ] ] ', rule[ f[ q[ '50% ] ] '[ null[ rule[ i[ a ] ] ', rule[ i[ x ] ] ] '] ]" aesop-with
   s"   by-aesop add[ safe apply a 50% [ a x ] ]" steps -> true }T
T{ s" rule[ f[ 'simp ] '[ null[ rule[ i[ a ] ] ] '] ]" aesop-with s"   by-aesop add[ simp [ a ] ]" steps -> true }T
T{ s" replace[ 'replace letDecl[ letIdDecl[ letId[ x ] null[ explicitBinder[ '( null[ y ] null[ ': a ] null[ ] ') ] ] null[ ] ': y ] ] ]" s"   by-replace x a explicit: y := y end x" steps -> true }T
: hole-alts ( c-addr u -- c-addr' u' )   \ of cases h, with this hole in its one alternative
  s" cases[ 'cases null[ elimTarget[ null[ ] h ] ] null[ ] null[ inductionAlts[ 'with null[ ] null[ inductionAlt[ null[ inductionAltLHS[ '| group[ null[ ] zero ] null[ x ] ] ] null[ '=> " msg-new -rot msg+ s"  ] ] ] ] ] ]" msg+ string-text ;
T{ s" syntheticHole[ '?_ ]" hole-alts s"   h by-cases-with~  | zero x => ?_~  by-end" steps -> true }T
T{ s" sliceLHS[ 'slice_lhs num[ '2 ] num[ '4 ] '=> convSeq[ convSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ]" s"   2 4 by-slice-lhs by-rfl by-end" steps
   s" tacticOn_goal_=>_[ 'on_goal null[ goalNum[ null[ ] num[ '2 ] ] ] '=> tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ]" s"   2 by-on-goal by-rfl by-end" steps
   s" tacticOn_goal_=>_[ 'on_goal null[ goalNum[ null[ '- ] num[ '2 ] ] ] '=> tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ]" s"   by-lean[ on_goal - 2 => rfl ]lean" steps -> true true true }T
T{ s" induction[ 'induction null[ elimTarget[ null[ ] h ] ', elimTarget[ null[ ] k ] ] null[ 'using r ] null[ ] null[ ] ]" s"   h k by-induction using: r" steps -> true }T
T{ s" seq_focus[ split[ 'split ] '<;> '[ null[ skip[ 'skip ] '; tacticRfl[ 'rfl ] ] '] ]" s"   by-split <;>[~    by-skip~    by-rfl~  ]" steps -> true }T
T{ s" tactic_<;>_[ a[ 'a ] '<;> tactic_<;>_[ b[ 'b ] '<;> c[ 'c ] ] ]" s"   by-lean[ a <;> b <;> c ]lean" steps -> true }T
T{ s" case[ 'case null[ caseArg[ binderIdent[ a ] null[ binderIdent[ one ] ] ] ] '=> tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact one ] ] ] ] ] 'nl exact[ 'exact one ]"
   s"   by-case: a one => one by-exact by-end~  ' one by-exact" steps -> true }T
T{ s" tacticNext_=>_[ 'next null[ binderIdent[ x ] ] '=> tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact x ] ] ] ] ]" s"   by-next x => x by-exact by-end" steps -> true }T
T{ s" classical[ 'classical tacticSeq[ tacticSeq1Indented[ null[ a[ 'a ] 'nl b[ 'b ] ] ] ] ]" s"   by-classical~  by-a~  by-b" steps -> true }T
\ A proof inside a term.
T{ s" exact[ 'exact app[ one null[ Term.paren[ hygienicLParen[ '( hygieneInfo[ ~ ] ] byTactic[ 'by tacticSeq[ tacticSeq1Indented[ null[ a[ 'a ] ] ] ] ] ') ] ] ] ]" s"   by by-a by-end one by-exact" steps -> true }T

\ One step with steps in it does not.
T{ s" cdot[ cdotTk[ '· ] tacticSeq[ tacticSeq1Indented[ null[ cdot[ cdotTk[ '· ] tacticSeq[ tacticSeq1Indented[ null[ a[ 'a ] ] ] ] ] ] ] ] ]"
   s"   {~    { by-a }~  }" steps -> true }T

\ ---- What a part of a step can be: a list for a value, nothing at all, a rule of no known kind;
\ a name that the proof brought has no tick.
T{ s" exact[ 'exact term[_][ '[ null[ x ] '] ] ]" s"   [ x ] by-exact" steps -> true }T
T{ s" split[ 'split %missing ]" s"   by-split" steps -> true }T
T{ s" simp[ 'simp null[ '[ null[ y ] '] ] ]" s"   by-simp[ ' y ]" steps -> true }T
T{ s" simp[ 'simp null[ '[ null[ a_name_of_forty_eight_characters_and_not_one_fewer ', a_name_of_forty_eight_characters_and_not_one_fewer ] '] ] ]"
   s"   by-simp[ ' a_name_of_forty_eight_characters_and_not_one_fewer~  ' a_name_of_forty_eight_characters_and_not_one_fewer ]" steps -> true }T
T{ s" intro[ 'intro null[ one ] ] 'nl simp[ 'simp null[ '[ null[ simpLemma[ null[ ] null[ ] one ] ] '] ] ]" s"   by-intro: one~  by-simp[ one ]" steps -> true }T
T{ s" simp[ 'simp null[ location[ 'at locationHyp[ null[ h ] %missing ] ] ] ]" s"   by-simp at[ h ]" steps -> true }T

\ ---- Alternatives.
: alts ( -- c-addr u ) s" inductionAlts[ 'with null[ ] null[ inductionAlt[ null[ inductionAltLHS[ '| group[ null[ ] zero ] null[ ] ] ] null[ '=> tacticSeq[ tacticSeq1Indented[ null[ a[ 'a ] ] ] ] ] ] inductionAlt[ null[ inductionAltLHS[ '| group[ null[ '@ ] ~succ ] null[ one ] ] ] null[ '=> tacticSeq[ tacticSeq1Indented[ null[ b[ 'b ] 'nl exact[ 'exact one ] ] ] ] ] ] ] ]" ;
create joined 4000 allot   variable joined#
: joined+ ( c-addr u -- ) tuck joined joined# @ + swap move joined# +! ;
: with-alts ( before-addr before-u -- c-addr u ) 0 joined# ! joined+ alts joined+ s"  ] ]" joined+ joined joined# @ ;
T{ s" cases[ 'cases null[ elimTarget[ null[ ] h ] ] null[ ] null[ " with-alts
   s"   h by-cases-with~  | zero => by-a~  | @succ one =>~    by-b~    one by-exact~  by-end" steps -> true }T
T{ s" induction[ 'induction null[ elimTarget[ null[ ] h ] ] null[ 'using r ] null[ 'generalizing null[ x y ] ] null[ " with-alts
   s"   h by-induction-with using: r generalizing[ x y ]~  | zero => by-a~  | @succ one =>~    by-b~    one by-exact~  by-end" steps -> true }T
T{ s" induction[ 'induction null[ elimTarget[ null[ ] h ] ] null[ 'using app[ f null[ x ] ] ] null[ ] null[ " with-alts
   s"   h by-induction-with f x $ by-using~  | zero => by-a~  | @succ one =>~    by-b~    one by-exact~  by-end" steps -> true }T
T{ s" induction[ 'induction null[ elimTarget[ null[ ] h ] ] null[ ] null[ ] null[ " with-alts
   s"   h by-induction-with~  | zero => by-a~  | @succ one =>~    by-b~    one by-exact~  by-end" steps -> true }T
\ (Two tags for one alternative have no words.)
T{ s" cases[ 'cases null[ elimTarget[ null[ ] h ] ] null[ ] null[ inductionAlts[ 'with null[ ] null[ inductionAlt[ null[ inductionAltLHS[ '| group[ null[ ] x ] null[ ] ] inductionAltLHS[ '| group[ null[ ] y ] null[ ] ] ] null[ '=> tacticSeq[ tacticSeq1Indented[ null[ a[ 'a ] ] ] ] ] ] ] ] ] ]"
   s"   h by-cases-with~  | x | y => by-a~  by-end" steps -> true }T
T{ s" cases[ 'cases null[ elimTarget[ null[ ] h ] ] null[ ] null[ ] ]" s"   h by-cases" steps -> true }T
T{ s" cases[ 'cases null[ elimTarget[ null[ ] h ] ] null[ ] null[ inductionAlts[ 'with null[ a[ 'a ] ] null[ ] ] ] ]" s"   by-lean[ cases h with a ]lean" steps
   s" cases[ 'cases null[ elimTarget[ null[ ] h ] ] null[ ] null[ inductionAlts[ 'with null[ ] null[ inductionAlt[ null[ inductionAltLHS[ '| group[ null[ ] x ] null[ ] ] ] null[ '=> syntheticHole[ '? '_ ] ] ] ] ] ] ]"
   s"   by-lean[ cases h with | x => ? _ ]lean" steps -> true true }T

\ ---- have and such, chains, by_cases.
: have-of ( decl-addr decl-u -- c-addr u ) 0 joined# ! s" tacticHave__[ 'have letConfig[ null[ ] ] letDecl[ letIdDecl[ " joined+ joined+ s"  ] ] ] 'nl exact[ 'exact one ]" joined+ joined joined# @ ;
T{ s" letId[ one ] null[ ] null[ typeSpec[ ': T ] ] ': e" have-of s"   T e by-have: one~  one by-exact" steps -> true }T
T{ s" letId[ one ] null[ ] null[ ] ': e" have-of s"   e by-have:= one~  one by-exact" steps -> true }T
T{ s" letId[ hygieneInfo[ x ] ] null[ ] null[ ] ': e" have-of s"   e by-have:= _~  ' one by-exact" steps -> true }T
T{ s" letId[ hole[ '_ ] ] null[ ] null[ ] ': e" have-of s"   e by-have:= '_~  ' one by-exact" steps -> true }T
T{ s" letId[ one ] null[ explicitBinder[ '( null[ x ] null[ ': A ] null[ ] ') ] ] null[ typeSpec[ ': T ] ] ': x" have-of
   s"   by-fact one A explicit: x T := x end one~  one by-exact" steps -> true }T
T{ s" letId[ one ] null[ ] null[ ] ': byTactic[ 'by tacticSeq[ tacticSeq1Indented[ null[ a[ 'a ] ] ] ] ]" have-of
   s"   by-fact one := by by-a end one~  one by-exact" steps -> true }T
T{ s" letId[ one ] null[ ] null[ typeSpec[ ': T ] ] ': byTactic[ 'by tacticSeq[ tacticSeq1Indented[ null[ a[ 'a ] 'nl b[ 'b ] ] ] ] ]" have-of
   s"   by-fact one T~  := by~    by-a~    by-b~  end one~  one by-exact" steps -> true }T
T{ s" tacticHave__[ 'have letConfig[ null[ '+ ] ] letDecl[ letIdDecl[ letId[ one ] null[ ] null[ ] ': e ] ] ]" s"   by-lean[ have + one : e ]lean" steps -> true }T
T{ s" tacticHave__[ 'have letConfig[ null[ '+ ] ] letDecl[ x ] ]" s"   by-lean[ have + x ]lean" steps
   s" tacticHave__[ 'have letConfig[ null[ ] ] letDecl[ letPatDecl[ x ] ] ]" s"   by-lean[ have x ]lean" steps -> true true }T
T{ s" tacticLet__[ 'let letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ x ] null[ ] null[ typeSpec[ ': T ] ] ': e ] ] ]" s"   T e by-let: x" steps
   s" tacticLet__[ 'let letConfig[ null[ ] ] letDecl[ letIdDecl[ letId[ x ] null[ y ] null[ ] ': e ] ] ]" s"   by-def x var: y := e end x" steps
   s" tacticLet__[ 'let letConfig[ null[ '+ ] ] letDecl[ letIdDecl[ letId[ x ] null[ ] null[ ] ': e ] ] ]" s"   by-lean[ let + x : e ]lean" steps
   s" replace[ 'replace letDecl[ letIdDecl[ letId[ x ] null[ ] null[ ] ': e ] ] ]" s"   e by-replace:= x" steps -> true true true true }T
T{ s" by[ 'by_cases ]" s"   by-by-cases" steps  s" tacticBy_cases_:_[ 'by_cases null[ one ': ] p ] 'nl exact[ 'exact one ]" s"   p by-cases: one~  one by-exact" steps
   s" tacticBy_cases_:_[ 'by_cases null[ ] p ]" s"   p by-by-cases" steps -> true true true }T
: steps-of-chain ( -- c-addr u ) s" calcSteps[ calcFirstStep[ term_=_[ a '= b ] null[ ': h ] ] null[ calcStep[ term_=_[ hole[ '_ ] '= c ] ': k ] ] ] ]" ;
T{ s" calcTactic[ 'calc calcSteps[ calcFirstStep[ term_=_[ a '= b ] null[ ': h ] ] null[ calcStep[ term_=_[ hole[ '_ ] '= c ] ': k ] ] ] ]"
   s"   by-calc[~    a b = h~    _ c = k~  ]" steps -> true }T
T{ s" exact[ 'exact calc[ 'calc calcSteps[ calcFirstStep[ term_=_[ a '= b ] null[ ': h ] ] null[ ] ] ] ]" s"   calc[~    a b = h~  ]~  by-exact" steps -> true }T
T{ s" calcTactic[ 'calc calcSteps[ calcFirstStep[ a null[ ] ] null[ calcStep[ term_=_[ hole[ '_ ] '= c ] ': k ] ] ] ]"
   s"   by-calc[~    a~    _ c = k~  ]" steps -> true }T
T{ s" calcTactic[ 'calc calcSteps[ calcFirstStep[ a null[ ] ] null[ ] ] ]" s"   by-lean[ calc a ]lean" steps -> true }T
T{ s" exact[ 'exact syntheticHole[ '? ~left ] ] 'nl exact[ 'exact syntheticHole[ '? '~_ ] ]" s"   ?: left by-exact~  ?_ by-exact" steps -> true }T

\ ---- Comments stand before the step in which they stood; a long Lean text keeps its lines.
T{ s" a[ 'a ] #one 'nl b[ 'b ]" s"   by-a~  \ one~  by-b" steps -> true }T

\ ---- Which trees say the same: `;` or a new line between two steps, a pattern in its wrappings.
variable tree1
: alike ( c-addr1 u1 c-addr2 u2 -- flag ) 2swap tree-of tree1 ! tree-of tree1 @ swap same-tree? ;
T{ s" null[ a '; b ]" s" null[ a null[ ] b ]" alike  s" null[ a null[ ] b ]" s" null[ a '; b ]" alike
   s" null[ a '; b ]" s" null[ a null[ c ] b ]" alike  s" null[ a ', b ]" s" null[ a null[ ] b ]" alike
   s" null[ a ': b ]" s" null[ a null[ ] b ]" alike -> true true false true false }T
T{ s" k[ rcasesPatLo[ rcasesPatMed[ null[ x ] ] null[ ] ] ]" s" k[ x ]" alike  s" k[ rcasesPatLo[ rcasesPatMed[ null[ x ] ] null[ T ] ] ]" s" k[ x ]" alike
   s" k[ rcasesPatMed[ null[ x '| y ] ] ]" s" k[ x ]" alike -> true false false }T
\ And an action with `;` behind it or a new line; not another action.
T{ s" doSeqItem[ a null[ '; ] ]" s" doSeqItem[ a null[ ] ]" alike other-signs?  s" doSeqItem[ a null[ ] ]" s" doSeqItem[ a null[ '; ] ]" alike other-signs?
   s" doSeqItem[ a null[ '; ] ]" s" doSeqItem[ b null[ ] ]" alike  s" doSeqItem[ a null[ ] ]" s" doSeqItem[ a null[ ] ]" alike other-signs?
   -> true true true true false true false }T
\ ---- suffices, set, tfae_have, choose; names behind a step; one is a library name before.
T{ s" tacticSuffices_[ 'suffices sufficesDecl[ group[ one ': ] A fromTerm[ 'from x ] ] ] 'nl exact[ 'exact one ]"
   s"   A x by-suffices: one~  one by-exact" steps -> true }T
T{ s" tacticSuffices_[ 'suffices sufficesDecl[ hygieneInfo[ ~ ] A byTactic'[ 'by tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ] ] ] 'nl exact[ 'exact one ]"
   s"   A by by-rfl by-end by-suffices: _~  ' one by-exact" steps -> true }T
T{ s" tfaeHave[ 'tfae_have tfaeHaveDecl[ tfaeHaveIdDecl[ tfaeHaveIdLhs[ binder[ one ': ] tfaeType[ num[ '1 ] impArrow[ impTo[ '→ ] ] num[ '2 ] ] ] ':= x ] ] ] 'nl exact[ 'exact one ]"
   s"   1 2 → x by-tfae-have: one~  one by-exact" steps -> true }T
T{ s" tfaeHave[ 'tfae_have tfaeHaveDecl[ tfaeHaveIdDecl[ tfaeHaveIdLhs[ hygieneInfo[ ~ ] tfaeType[ num[ '1 ] impArrow[ impFrom[ '← ] ] num[ '2 ] ] ] ':= x ] ] ]"
   s"   by-lean[ tfae_have 1 ← 2 := x ]lean" steps -> true }T
T{ s" setTactic[ 'set null[ ] setArgsRest[ binderIdent[ x ] null[ ': A ] ':= y null[ 'with null[ '← ] binderIdent[ one ] ] ] ] 'nl exact[ 'exact one ]"
   s"   A y by-set: x with[ <- one ]~  one by-exact" steps -> true }T
T{ s" setTactic[ 'set null[ ] setArgsRest[ binderIdent[ x ] null[ ] ':= y null[ 'with null[ ] binderIdent[ one ] ] ] ] 'nl setTactic[ 'set null[ ] setArgsRest[ binderIdent[ x ] null[ ] ':= y null[ ] ] ]"
   s"   y by-set:= x with[ one ]~  y by-set:= x" steps -> true }T
T{ s" setTactic[ 'set null[ '! ] setArgsRest[ binderIdent[ x ] null[ ] ':= y null[ ] ] ]"
   s"   by-lean[ set ! x := y ]lean" steps -> true }T
T{ s" choose[ 'choose null[ ] null[ chooseBinder[ binderIdent[ x ] ] chooseBinder[ binderIdent[ one ] ] ] null[ 'using h ] ] 'nl exact[ 'exact one ]"
   s"   h by-choose[ x one ]~  one by-exact" steps -> true }T
T{ s" tacticChoose!___Using_[ 'choose! null[ chooseBinder[ binderIdent[ x ] ] ] null[ 'using h ] ]" s"   h by-choose![ x ]" steps
   s" tacticChoose!___Using_[ 'choose! null[ chooseBinder[ binderIdent[ x ] ] ] null[ ] ]" s"   by-lean[ choose! x ]lean" steps -> true true }T
T{ s" choose[ 'choose null[ ] null[ chooseBinder[ binderIdent[ x ] ] ] null[ ] ]"
   s"   by-lean[ choose x ]lean" steps -> true }T
T{ s" splitIfs[ 'split_ifs null[ ] null[ 'with null[ binderIdent[ one ] binderIdent[ hole[ '_ ] ] ] ] ] 'nl exact[ 'exact one ]"
   s"   by-split-ifs with[ one _ ]~  one by-exact" steps -> true }T
T{ s" contrapose[ 'contrapose null[ h null[ 'with one ] ] ] 'nl exact[ 'exact one ]"
   s"   h by-contrapose with[ one ]~  one by-exact" steps -> true }T
T{ s" byCases![ 'by_cases! optConfig[ null[ ] ] null[ one ': ] A ] 'nl exact[ 'exact one ]"
   s"   A by-cases!: one~  one by-exact" steps -> true }T
T{ s" byCases![ 'by_cases! optConfig[ null[ ] ] null[ ] A ]"
   s"   by-lean[ by_cases! A ]lean" steps -> true }T
T{ s" useSyntax[ 'use null[ ] group[ ] null[ x ', one ] ] 'nl useSyntax[ 'use null[ ] group[ ] null[ x ] ]"
   s"   by-use[ ' x ' one ]~  x by-use" steps -> true }T
T{ s" linarith[ 'linarith null[ ] linarithArgsRest[ optConfig[ null[ ] ] null[ ] null[ ] ] ]"
   s"   by-linarith" steps -> true }T
T{ s" rintro[ 'rintro null[ one[ clear[ '- ] ] ] null[ ] ]"
   s"   by-rintro[ - ]" steps -> true }T
T{ s" simpaUsingBang[ 'simpa null[ ] null[ ] simpaUsingBangArgsRest[ optConfig[ null[ ] ] null[ ] null[ 'only ] null[ simpArgs[ '[ null[ simpLemma[ null[ ] null[ ] x ] ] '] ] ] 'using! y ] ]" s"   y by-simpa-only-using![ ' x ]" steps
   s" simpaUsingBang[ 'simpa null[ '? ] null[ ] simpaUsingBangArgsRest[ optConfig[ null[ ] ] null[ ] null[ ] null[ ] 'using! y ] ]" s"   by-lean[ simpa ? using! y ]lean" steps -> true true }T
:noname ( c-addr u -- flag ) s" one" is= ; is pattern-variable?
T{ s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ one ] ] '=> tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact app[ one null[ x ] ] ] ] ] ] ] matchAlt[ '| null[ null[ y ] ] '=> tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact app[ one null[ x ] ] ] ] ] ] ] ] ] ]"
   s"   x by-match-with~  | one => one x $ by-exact~  | y => x one by-exact~  by-end" steps -> true }T
:noname ( c-addr u -- false ) 2drop false ; is pattern-variable?
\ ---- Steps with others in them: match, first, conv; and those with a word between values.
T{ s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ e ': ] x ] ', matchDiscr[ null[ ] y ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ x ', y ] '| null[ y ', x ] ] '=> tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ] ] ] ]"
   s"   x equation: e y by-match-with~  | x y | y x => by-rfl~  by-end" steps
   s" match[ 'match null[ ] null[ ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> hole[ '_ ] ] ] ] ]" s"   by-lean[ match x with | x => _ ]lean" steps
   s" match[ 'match null[ ] null[ x ] null[ matchDiscr[ null[ ] x ] ] 'with matchAlts[ null[ ] ] ]" s"   by-lean[ match x x with ]lean" steps -> true true true }T
T{ s" first[ 'first null[ group[ '| tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ] group[ '| tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] '; tacticRfl[ 'rfl ] ] ] ] ] ] ]"
   s"   by-first~  | by-rfl~  |~    by-rfl~    by-rfl~  by-end" steps -> true }T
\ A name that a step brought ends with its alternative.
T{ s" first[ 'first null[ group[ '| tacticSeq[ tacticSeq1Indented[ null[ intro[ 'intro null[ one ] ] 'nl exact[ 'exact one ] ] ] ] ] group[ '| tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact one ] ] ] ] ] ] ] 'nl exact[ 'exact one ]"
   s"   by-first~  |~    by-intro: one~    one by-exact~  | ' one by-exact~  by-end~  ' one by-exact" steps -> true }T
T{ s" convRHS[ 'conv_rhs null[ ] null[ ] '=> convSeq[ convSeq1Indented[ null[ arg[ 'arg argArg[ null[ ] null[ ] num[ '1 ] ] ] '; enter[ 'enter '[ null[ enterArg[ argArg[ null[ ] null[ ] num[ '1 ] ] ] ', enterArg[ binderIdent[ x ] ] ] '] ] ] ] ] ]"
   s"   by-conv-rhs~    1 by-arg~    by-enter[ 1 x ]~  by-end" steps
   s" conv[ 'conv null[ 'at h ] null[ ] '=> convSeq[ convSeq1Indented[ null[ lhs[ 'lhs ] ] ] ] ]" s"   by-conv-at: h by-lhs by-end" steps
   s" conv[ 'conv null[ ] null[ 'in null[ ] x ] '=> convSeq[ convSeq1Indented[ null[ lhs[ 'lhs ] ] ] ] ]" s"   x by-conv-in by-lhs by-end" steps
   s" conv[ 'conv null[ 'at h ] null[ 'in null[ ] x ] '=> convSeq[ convSeq1Indented[ null[ lhs[ 'lhs ] ] ] ] ]" s"   by-lean[ conv at h in x => lhs ]lean" steps
   s" conv[ 'conv null[ ] null[ ] '=> convSeq[ convSeq1Indented[ null[ arg[ 'arg argArg[ null[ '@ ] null[ ] num[ '1 ] ] ] ] ] ] ]" s"   by-conv by-lean[ arg @ 1 ]lean by-end" steps
   -> true true true true true }T
T{ s" byContra[ 'by_contra null[ rcasesPatMed[ null[ one[ e ] ] ] ] null[ ] ] null[ ] tacticRfl[ 'rfl ]" s"   by-by-contra: e~  by-rfl" steps
   s" byContra[ 'by_contra null[ rcasesPatMed[ null[ one[ e ] ] ] ] null[ ': x ] ]" s"   x by-by-contra: e" steps
   s" byContra[ 'by_contra null[ rcasesPatMed[ null[ tuple[ '⟨ null[ e ', k ] '⟩ ] ] ] ] null[ ': x ] ]" s"   by-lean[ by_contra ⟨ e , k ⟩ : x ]lean" steps -> true true true }T
T{ s" repeat'[ 'repeat' tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ]" s"   by-repeat' by-rfl by-end" steps -> true }T
T{ s" induction[ 'induction null[ elimTarget[ null[ ] h ] ] null[ ] null[ ] null[ inductionAlts[ 'with null[ ] null[ inductionAlt[ null[ inductionAltLHS[ '| group[ null[ ] mk ] null[ k ] ] ] null[ ] ] ] ] ] ] null[ ] exact[ 'exact k ]"
   s"   h by-induction-with~  | mk k~  by-end~  k by-exact" steps -> true }T
T{ s" introv[ 'introv null[ binderIdent[ x ] binderIdent[ hole[ '_ ] ] ] ]" s"   by-introv[ x _ ]" steps
   s" introv[ 'introv null[ binderIdent[ e ] ] ]" s"   by-introv: e" steps -> true true }T
T{ s" clearExceptTactic[ 'clear '* '- null[ x y ] ]" s"   by-clear-except[ x y ]" steps
   s" clearExceptTactic[ 'clear '* '- null[ ] ]" s"   by-clear-except[ ]" steps -> true true }T
T{ s" lift[ 'lift x 'to y null[ 'using h ] null[ 'with m null[ k ] null[ ] ] ]" s"   x y h by-lift-using with[ m k ]" steps
   s" lift[ 'lift x 'to y null[ ] null[ ] ]" s"   x y by-lift" steps -> true true }T
T{ s" wlog![ 'wlog! optConfig[ null[ ] ] binderIdent[ e ] ': x null[ ] null[ ] ]" s"   x by-wlog!: e" steps
   s" wlog![ 'wlog! optConfig[ null[ '+x ] ] binderIdent[ e ] ': x null[ ] null[ ] ]" s"   by-lean[ wlog! +x e : x ]lean" steps -> true true }T
T{ s" congrConfigWith[ 'congr null[ ] null[ num[ '1 ] ] 'with null[ one[ a ] one[ b ] ] null[ ] ]" s"   1 by-congr with[ a b ]" steps
   s" congrConfigWith[ 'congr null[ ] null[ ] 'with null[ one[ a ] ] null[ ] ]" s"   by-congr with[ a ]" steps
   s" congrConfigWith[ 'congr null[ ] null[ ] 'with null[ one[ a ] ] null[ ': num[ '1 ] ] ]" s"   by-lean[ congr with a : 1 ]lean" steps -> true true true }T
T{ s" tacticApply_At_[ 'apply h 'at k ]" s"   h by-apply at[ k ]" steps -> true }T
T{ s" wlog[ 'wlog binderIdent[ e ] ': x null[ 'generalizing null[ y ] ] null[ 'with binderIdent[ k ] ] ]" s"   x by-wlog: e generalizing[ y ] with[ k ]" steps
   s" wlog[ 'wlog binderIdent[ e ] ': x null[ ] null[ ] ]" s"   x by-wlog: e" steps -> true true }T
T{ s" byContra![ 'by_contra! optConfig[ null[ ] ] null[ one[ e ] ] null[ ': x ] ]" s"   x by-by-contra!: e" steps
   s" byContra![ 'by_contra! optConfig[ null[ ] ] null[ ] null[ ] ]" s"   by-by-contra!" steps
   s" byContra![ 'by_contra! optConfig[ null[ ] ] null[ one[ e ] '| one[ k ] ] null[ ] ]" s"   by-lean[ by_contra! e | k ]lean" steps
   s" byContra![ 'by_contra! optConfig[ null[ ] ] null[ tuple[ '⟨ null[ e ', k ] '⟩ ] ] null[ ] ]" s"   by-by-contra![ << e k >> ]" steps -> true true true true }T
T{ s" byContra![ 'by_contra! optConfig[ null[ configItem[ posConfigItem[ '+ ~k ] ] ] ] null[ one[ e ] ] null[ ] ]" s"   by-lean[ by_contra! +k e ]lean" steps -> true }T
T{ s" generalize[ 'generalize null[ generalizeArg[ null[ e ': ] x '= k ] ] null[ location[ 'at locationHyp[ null[ h ] ] ] ] ]" s"   x k = equation: e by-generalize at[ h ]" steps
   s" generalize[ 'generalize null[ generalizeArg[ null[ ] x '= k ] ] null[ ] ]" s"   x k = by-generalize" steps
   s" generalize[ 'generalize null[ generalizeArg[ null[ ] x '= k ] ', generalizeArg[ null[ ] x '= k ] ] null[ ] ]" s"   by-lean[ generalize x = k , x = k ]lean" steps -> true true true }T
T{ s" simp[ 'simp optConfig[ null[ ] ] null[ discharger[ '( patternIgnore[ 'disch ] ':= tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ') ] ] null[ 'only ] null[ '[ null[ simpLemma[ null[ ] null[ ] x ] ] '] ] ]" s"   by-simp-only[ disch[ by-rfl ] ' x ]" steps
   s" simp[ 'simp optConfig[ null[ ] ] null[ discharger[ '( patternIgnore[ 'discharger ] ':= tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ') ] ] null[ ] null[ '[ null[ simpLemma[ null[ ] null[ ] x ] ] '] ] ]" s"   by-simp[ discharger[ by-rfl ] ' x ]" steps -> true true }T
\ ---- Variables with a value; its own theorem takes none for them.
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ explicitBinder[ '( null[ x ] null[ ': A ] null[ binderDefault[ ':= y ] ] ') ] ] typeSpec[ ': B ] ] declValSimple[ ': app[ t null[ y ] ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  A y default: x\n  B\n:= ' t y $\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ explicitBinder[ '( null[ x z ] null[ ': A ] null[ binderTactic[ ':= 'by tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] ] ] ] ] ] ') ] ] typeSpec[ ': B ] ] declValSimple[ ': app[ t null[ y ] ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  A by by-rfl by-end default:[ x z ]\n  B\n:= ' t y $\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ explicitBinder[ '( null[ x ] null[ ': A ] null[ binderTactic[ ':= 'by tacticSeq[ tacticSeq1Indented[ null[ tacticRfl[ 'rfl ] '; tacticRfl[ 'rfl ] ] ] ] ] ] ') ] ] typeSpec[ ': B ] ] declValSimple[ ': app[ t null[ y ] ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  A by by-lean[ rfl ; rfl ]lean by-end default: x\n  B\n:= ' t y $\nend t" becomes -> true }T
T{ s" declaration[ declModifiers[ ] theorem[ 'theorem declId[ t null[ ] ] declSig[ null[ explicitBinder[ '( null[ x ] null[ ': A ] null[ binderTactic[ ':= 'by tacticSeq[ tacticSeq1Indented[ null[ exact[ 'exact fun[ 'fun basicFun[ null[ y ] null[ ] '↦ y ] ] ] ] ] ] ] ] ') ] ] typeSpec[ ': B ] ] declValSimple[ ': app[ t null[ y ] ] suffix[ ] null[ ] ] ] ]"
   s\" theorem t\n  A by by-lean[ exact fun y ↦ y ]lean by-end default: x\n  B\n:= ' t y $\nend t" becomes -> true }T
\ ---- exacts, and a fact by cases.
T{ s" exacts[ 'exacts '[ null[ x ', two ', app[ one null[ x ] ] ] '] ]" s"   by-exacts[ ' x ' two x one ]" steps -> true }T
T{ s" tacticHave__[ 'have letConfig[ null[ ] ] letDecl[ letEqnsDecl[ letId[ h ] null[ ] null[ typeSpec[ ': A ] ] matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] ] ] ]"
   s"   by-fact h A~    | x => x~  end h" steps -> true }T
T{ s" tacticHave__[ 'have letConfig[ null[ ] ] letDecl[ letEqnsDecl[ letId[ hygieneInfo[ ~ ] ] null[ ] null[ typeSpec[ ': A ] ] matchAlts[ null[ matchAlt[ '| null[ null[ x ] ] '=> x ] ] ] ] ] ]"
   s"   by-fact _ A~    | x => x~  end _" steps -> true }T
.( tests/text/step-words.fs: all tests passed) cr bye
