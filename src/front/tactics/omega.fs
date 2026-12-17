\ by-omega: Lean 4.35.0's omega (src/lean/Lean/Elab/Tactic/Omega/
\ Frontend.lean:703-711, evalOmega with the default configuration):
\ assumption at reducible-and-instances transparency, else omegaTactic
\ (omega/omega.fs): the goal made False (falseOrByContra), the linear
\ arithmetic facts of the hypotheses over Int and Nat (with Fin, min,
\ max, if-then-else, division and remainder by numerals) refuted by the
\ omega algorithm, and the proof kept in a helper theorem.
\   theorem t ( x y : Nat ) ( h : x < y ) : x + 1 <= y := by omega
\ Errors: Lean's "omega could not prove the goal" when no hypothesis
\ gives a usable constraint; the counterexample text when some do is not
\ supported yet, nor are omega's configuration options: a case the port
\ does not cover is 99 (lf-tac-ported), omega's reason in its detail.
\ Untrusted: the kernel checks the helper and the proof. State: none.

require ../tactic-api.fs
require ./assumption.fs
require ../omega/omega.fs

660 lfa-lean s" omega could not prove the goal:" lfa-code: lfa-e-omega
lfa-e-omega lfa-message-of s\" \nNo usable constraints found. You may need to unfold "
  lfa-more,
lfa-e-omega lfa-message-of
  s" definitions so `omega` can see linear arithmetic facts about " lfa-more,
lfa-e-omega lfa-message-of s" `Nat` and `Int`, which may also involve multiplication, "
  lfa-more,
lfa-e-omega lfa-message-of s" division, and modular remainder by constants." lfa-more,
tac-shape-plain lf-tactic: by-omega constant tac-k-omega
s" omega" tac-k-omega lf-tactic-lean!

: tom-fail ( -- ) lfa-e-omega lf-tac-stop ;
' tom-fail is om-fail-hook
: tom-why. ( c-addr u -- outcome ) s" omega: " lf-pp-emit lf-pp-emit outcome-ok ;
: tom-why ( c-addr u -- ) 2 ['] tom-why. lf-tac-detail-n ;
' tom-why is om-why
\ liftMetaFinishingTactic: omega's body, a case it does not port 99.
: tom-tac ( goal -- goals ) ['] lf-omega-goal lf-tac-ported 0 ;
: tom-omega ( -- ) lf-tac-step ['] tom-tac lf-lift-meta-tactic ;
: tom-assumption ( -- ) ['] tas-row lf-tr-instances lf-tac-at ;
: tom-run ( i -- ) drop ['] tom-omega ['] tom-assumption 2 lf-tac-first-of ;
' tom-run tac-k-omega lf-tactic-action!
