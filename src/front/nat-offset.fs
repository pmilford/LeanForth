\ Nat values and offsets of the front end's unifier (plan FE1c; ADR 0021
\ D6): ports of Lean 4.35.0's evalNat, isOffset? and mkOffset
\ (Lean/Meta/Offset.lean) with mkNatLit and mkNatAdd (Lean/Expr.lean).
\ - lf-meta-eval-nat ( e -- n flag outcome ): evalNat, left to right: a
\   literal, an annotation's term, Nat.zero, OfNat.ofNat _ n
\   (instOfNatNat _), Nat.succ a, and addition, subtraction,
\   multiplication, division, modulo and power as Nat.op a b, Op.op _ i
\   a b, Pow.pow _ _ i a b and HOp.hOp _ _ _ i a b with Nat's instances
\   (matched by shape, as Lean's Structural testers do); anything else,
\   a guard that fails or an exponent above 256 has no value (flag false).
\ - lf-meta-offset ( e -- s k flag outcome ): isOffset?: e is s + k, k
\   counted through Nat.succ and additions whose second argument has a
\   value (Nat.add, and Add.add and HAdd.hAdd with Nat's own instance);
\   flag false when e is no addition or successor at all.
\   lf-meta-offset-step ( e k -- e' k' code outcome ), with
\   lf-meta-offset-inst ( e -- inst want outcome ) and
\   lf-meta-offset-add ( e k -- e' k' code outcome ), is one layer of it
\   for a caller that has isDefEq (front/defeq.fs): lf-off-more (taken),
\   lf-off-none (the end) or lf-off-ask (an instance to test, below).
\ - lf-meta-mk-offset ( e k -- e' outcome ): mkOffset: e for k = 0, the
\   literal k when e's value is 0, else e + k (mkNatAdd: HAdd.hAdd.{0,0,0}
\   Nat Nat Nat (instHAdd.{0} Nat instAddNat) e k); a literal k is
\   OfNat.ofNat.{0} Nat k (instOfNatNat k) (lf-meta-nat-lit ( u -- term
\   outcome ), mkNatLit; lf-meta-nat-of-lit ( lit -- term outcome ) the
\   same of a raw literal leaf, a value of any size).
\ - lf-meta-nat ( -- term outcome ): the constant Nat; lf-meta-string
\   ( -- term outcome ) the constant String (a string literal's type,
\   Lean's Literal.type; statement slice C).
\ - lf-meta-ctor-if-lit ( e -- e' outcome ): toCtorIfLit (WHNF.lean:23)
\   for a natural literal: 0 is Nat.zero, v > 0 Nat.succ of the raw
\   literal v - 1 (unsupported beyond a cell); any other term is itself
\   (a string literal is front/whnf.fs's).
\ - lf-meta-cleanup-offset ( e -- e' outcome ): cleanupNatOffsetMajor
\   (WHNF.lean:216): for isOffset? e = (s, k), s when k = 0, Nat.succ s
\   when k = 1, else Nat.succ (s + (k - 1)) (mkNatAdd, mkNatLit); e when
\   it is no offset. Both are reduceRec's clean-up of a major premise.
\ The shapes it matches use term-eqv.fs's lf-meta-app-of? and
\ lf-meta-nth-arg.
\ Values are unsigned cells (below 2^64 on a 64-bit host), added and
\ compared unsigned. A metavariable is read as Lean's match_expr reads it
\ (instantiateMVarsIfMVarApp): an assigned one's value is evaluated, an
\ unassigned one has no value. Never a guess: unsupported for a literal,
\ a value or an offset beyond a cell, an application of an assigned
\ metavariable, and, in lf-meta-offset, an instance of Add.add or
\ HAdd.hAdd that is not Nat's own node for node (Lean then asks isDefEq
\ at instances transparency: front/defeq.fs does, by the layer words).
\ Lean's warning for an exponent past exponentiation.threshold is not
\ given. A constant's name is made in the context's name store
\ when it has none yet, as Lean's mkNatLit and mkNatAdd name constants
\ without asking the environment (in a fed context above the input's
\ marks; a text's run has its own names, S1 merge B).
\ Outcomes: ok; unsupported as above; full when a store or the heap has
\ no room; invalid for a level store whose first level is not zero.
\ Untrusted. State: the record no (the universe-argument pairs of a
\ constant being made) and the slabs no-stack (evalNat's terms still to
\ evaluate) and no-vals (its values so far), in the checker context
\ (ADR 0009); isOffset?'s layers keep theirs on the stack. Loads in
\ decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/texts.fs
require ../core/terms.fs
require ../core/names.fs
require ../core/compact-names.fs
require ../core/levels.fs
require ../core/literals.fs
require ../core/constant-references.fs
require ../core/constant-term-boundary.fs
require ../core/generation-handles.fs
require ../core/mvar-leaves.fs
require ../core/annotations.fs
require ./meta-spine.fs
require ./mvars.fs
require ./term-eqv.fs

begin-structure /no
  field: no-k           \ a constant being made: its number of universe arguments
  6 cells +field no-pairs \ and its (level, identity) pairs, up to three
end-structure
/no context-record: no
1 cells context-slab: no-stack

\ ---- Constants by name, their universe arguments all zero.
: no-split ( c-addr u -- c-addr i rest u' )
  2dup s" ." search if 2>r r@ - 2r> 1 /string else 2drop 0 -1 then ;
: no-seek ( prefix c-addr i -- name outcome )
  lf-name-str room-result ;
: no-name ( c-addr u -- name outcome )
  0 -rot begin no-split 2>r no-seek ok-then? 0= if 2r> 2drop no-result exit then
  2r> dup 0< until 2drop outcome-ok ;
: no-pair ( i -- addr ) 2* cells no no-pairs + ;
: no-zero? ( -- flag ) 0 lf-level-tag@ lf-level-tag-zero = ;
: no-zeros ( k -- outcome )
  no-zero? 0= if drop outcome-invalid exit then
  0 ?do 0 lf-level-identity 0=
  if unloop outcome-invalid exit then 0 i no-pair 2! loop outcome-ok ;
: no-ref ( name -- term outcome )
  lf-name-generation @ 0 no-pair no no-k @ lf-cref-new 0= if -1 outcome-full exit then
  lf-cterm-new lf-made-term ;
: no-const ( c-addr u k -- term outcome )
  no no-k ! no-name ok-then? 0= if no-result exit then
  no no-k @ no-zeros dup ok? if drop no-ref else nip no-result then ;
: no-app ( f a outcome -- t outcome )
  dup ok? 0= if nip nip no-result exit then
  drop lf-term-app room-result ;
: lf-meta-nat ( -- term outcome ) s" Nat" 0 no-const ;
: lf-meta-string ( -- term outcome ) s" String" 0 no-const ;
: no-lit ( u -- term outcome ) lf-hterm-cell lf-made-term ;

\ ---- mkNatLit and mkNatAdd.
: no-app-nat ( f outcome -- t outcome )
  ok-then? if lf-meta-nat no-app else no-result then ;
: no-ofnat ( -- f outcome ) s" OfNat.ofNat" 1 no-const no-app-nat ;
: no-inst-lit ( lit -- t outcome )
  s" instOfNatNat" 0 no-const ok-then? if swap outcome-ok no-app else nip no-result then ;
: lf-meta-nat-of-lit ( lit -- term outcome )
  no-ofnat ok-then? 0= if nip no-result exit then
  over outcome-ok no-app ok-then? 0= if nip no-result exit then swap no-inst-lit no-app ;
: lf-meta-nat-lit ( u -- term outcome ) no-lit ['] lf-meta-nat-of-lit ok-apply ;
: no-inst-hadd ( -- t outcome )
  s" instHAdd" 1 no-const no-app-nat ok-then? 0= if no-result exit then
  s" instAddNat" 0 no-const no-app ;
: no-hadd3 ( -- f outcome ) s" HAdd.hAdd" 3 no-const no-app-nat no-app-nat no-app-nat ;
: no-hadd-inst ( -- f outcome )
  no-hadd3 ok-then? 0= if no-result exit then no-inst-hadd no-app ;
: no-add ( a b -- t outcome )
  swap no-hadd-inst ok-then? 0= if nip nip no-result exit then
  swap outcome-ok no-app ok-then? 0= if nip no-result exit then swap outcome-ok no-app ;

\ ---- Shapes (Lean's match_expr), by term-eqv.fs's lf-meta-app-of?.
: no-inst-addnat? ( t -- flag ) 0 s" instAddNat" lf-meta-app-of? ;
: no-inst-hadd? ( t -- flag )
  dup 2 s" instHAdd" lf-meta-app-of?
  if 1 2 lf-meta-nth-arg no-inst-addnat? else drop false then ;
: no-inst-ofnat? ( t -- flag ) 1 s" instOfNatNat" lf-meta-app-of? ;
\ evalNat's operations (Offset.lean:41-63), op 0 .. 5 (add, sub, mul,
\ div, mod, pow), by number of arguments: Nat.op a b, Op.op _ i a b
\ (NatPow.pow for pow), Pow.pow _ _ i a b, HOp.hOp _ _ _ i a b; each
\ instance tested as Lean's Structural testers (NatInstTesters.lean) test
\ it, by shape: Nat's own instance (no-insts), inside instHOp _ i
\ (instHPow _ _ i) and instPowNat _ i.
texts-begin texts+ Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.pow
texts-end constant no-ops2
texts-begin texts+ Add.add Sub.sub Mul.mul Div.div Mod.mod NatPow.pow
texts-end constant no-ops4
texts-begin texts+ HAdd.hAdd HSub.hSub HMul.hMul HDiv.hDiv HMod.hMod
  texts+ HPow.hPow
texts-end constant no-ops6
texts-begin texts+ instAddNat instSubNat instMulNat Nat.instDiv Nat.instMod
  texts+ instNatPowNat
texts-end constant no-insts
texts-begin texts+ instHAdd instHSub instHMul instHDiv instHMod
texts-end constant no-hinsts
5 constant no-pow-op
: no-ops ( n -- table | 0 )
  case 2 of no-ops2 endof 4 of no-ops4 endof 6 of no-ops6 endof 0 swap endcase ;
: no-pow5? ( head n -- flag )
  5 = if s" Pow.pow" lf-meta-const-named? else drop false then ;
\ An operation's index and number of arguments, or -1.
: no-op-of ( head n -- op n | -1 )
  2dup no-pow5? if 2drop no-pow-op 5 exit then
  tuck no-ops ?dup if ['] lf-meta-const-named? swap texts-index else drop -1 then
  dup 0< if nip else swap then ;
: no-op ( t -- op n | -1 ) lf-meta-head-args no-op-of ;
: no-last ( i k -- arg ) dup 1- swap lf-meta-nth-arg ;
: no-inst? ( i op -- flag ) no-insts texts-at lf-meta-const-named? ;
: no-pow? ( i -- flag )   \ instPowNat _ instNatPowNat
  dup 2 s" instPowNat" lf-meta-app-of?
  if 2 no-last no-pow-op no-inst? else drop false then ;
: no-hpow? ( i -- flag )   \ instHPow _ _ (instPowNat _ instNatPowNat)
  dup 3 s" instHPow" lf-meta-app-of? if 3 no-last no-pow? else drop false then ;
: no-hname? ( i op -- flag )
  swap lf-meta-head-args 2 = if swap no-hinsts texts-at lf-meta-const-named?
  else 2drop false then ;
: no-hop? ( i op -- flag )   \ instHOp _ (Nat's Op instance)
  2dup no-hname? if swap 2 no-last swap no-inst? else 2drop false then ;
: no-h? ( i op -- flag ) dup no-pow-op < if no-hop? else drop no-hpow? then ;
\ An arm's guard: its instance, the argument three before the last.
: no-g4 ( t op -- flag ) swap 1 4 lf-meta-nth-arg swap no-inst? ;
: no-g5 ( t op -- flag ) drop 2 5 lf-meta-nth-arg no-pow? ;
: no-g6 ( t op -- flag ) swap 3 6 lf-meta-nth-arg swap no-h? ;
\ n is 2, 4, 5 or 6 (no-op-of's operations): 6 the last case.
: no-guard? ( t op n -- flag )
  case 2 of 2drop true endof 4 of no-g4 endof 5 of no-g5 endof drop no-g6 0 endcase ;

\ ---- evalNat (Offset.lean:28), in Lean's order with no host recursion:
\ no-stack holds the terms still to evaluate, the first on top, and,
\ below an operation's operands, its own term under the mark no-apply;
\ no-vals the values so far. A step's code: 0 go on, 1 no value (the
\ whole has none, as a failure ends Lean's evalNat).
-2 constant no-apply
1 cells context-slab: no-vals
: no-push ( t -- outcome ) no-stack slab-push ;
: no-pop ( -- t ) no-stack slab-pop ;
: no-val ( u -- code outcome ) no-vals slab-push 0 swap ;
: no-none-step ( x -- code outcome ) drop 1 outcome-ok ;
: no-mark ( t -- outcome ) no-push no-apply no-push outcome-and ;
\ An operation's two operands, the first on top.
: no-push-sides ( t -- code outcome )
  lf-meta-args2 no-push swap no-push outcome-and 0 swap ;
: no-op-step ( t -- code outcome )
  dup no-mark ok-then? if no-push-sides else 0 swap then ;
: no-succ-step ( t -- code outcome )
  dup no-mark swap 0 1 lf-meta-nth-arg no-push outcome-and 0 swap ;
: no-lit-step ( lit -- code outcome )
  dup lf-lit-small? if lf-lit-cell no-val else drop 0 outcome-unsupported then ;
: no-ofnat-step ( t -- code outcome )
  dup 2 3 lf-meta-nth-arg no-inst-ofnat?
  if 1 3 lf-meta-nth-arg no-push 0 swap else no-none-step then ;
\ An operation whose guard fails has no value (Lean's guard).
: no-arm-step ( t -- code outcome )
  dup dup no-op no-guard? if no-op-step else no-none-step then ;
: no-app-step ( t -- code outcome )
  dup lf-meta-succ? if no-succ-step exit then
  dup 3 s" OfNat.ofNat" lf-meta-app-of? if no-ofnat-step exit then
  dup no-op 0< if no-none-step else drop no-arm-step then ;
\ A term whose head is a metavariable: an assigned one's value, or no
\ value; an application of an assigned one unsupported (Lean instantiates
\ it and beta-reduces).
: no-mvar-step ( t -- code outcome )
  dup lf-meta-head lf-mvar-value 0= if drop 1 outcome-ok exit then
  over lf-mvar? if nip no-push 0 swap else 2drop 0 outcome-unsupported then ;
: no-term-step ( t -- code outcome )
  lf-annot-strip dup lf-meta-mvar-headed? if no-mvar-step exit then
  dup lf-term-tag@ lf-tag-lit = if no-lit-step exit then
  dup 0 s" Nat.zero" lf-meta-app-of? if drop 0 no-val exit then
  dup lf-meta-app? if no-app-step else no-none-step then ;
\ The operations on unsigned cells ( a b -- v flag ), by op (no-calcs),
\ false past a cell (unsupported, never a guess): a - b is 0 when b is
\ larger, a / 0 is 0, a % 0 is a; an exponent above
\ exponentiation.threshold (256) leaves no value (checkExponent; Lean's
\ warning is not given).
: no-add2 ( a b -- v flag ) over + tuck u> 0= ;
: no-sub2 ( a b -- v flag ) 2dup u< if 2drop 0 else - then true ;
: no-mul2 ( a b -- v flag ) um* 0= ;
: no-div2 ( a b -- v flag ) ?dup if 0 swap um/mod nip else drop 0 then true ;
: no-mod2 ( a b -- v flag ) ?dup if 0 swap um/mod drop then true ;
: no-pow2 ( a b -- v flag )
  1 swap 0 ?do over um* if unloop nip false exit then loop nip true ;
align here ' no-add2 , ' no-sub2 , ' no-mul2 , ' no-div2 , ' no-mod2 , ' no-pow2 ,
constant no-calcs
: no-vals2 ( -- a b ) no-vals slab-pop no-vals slab-pop swap ;
: no-calc ( op -- v flag ) cells no-calcs + @ >r no-vals2 r> execute ;
: no-made ( v flag -- code outcome ) if no-val else drop 0 outcome-unsupported then ;
256 constant no-threshold
: no-big? ( op -- flag ) no-pow-op = no-vals slab-last @ no-threshold u> and ;
: no-binary ( op -- code outcome )
  dup no-big? if drop no-vals2 2drop 1 outcome-ok else no-calc no-made then ;
: no-apply-step ( -- code outcome )
  no-pop dup lf-meta-succ? if drop no-vals slab-pop 1 no-add2 no-made exit then
  no-op drop no-binary ;
: no-step ( x -- code outcome )
  dup no-apply <> if no-term-step else drop no-apply-step then ;
: no-none ( outcome -- 0 false outcome ) 0 swap false swap ;
: no-run ( -- n flag outcome )
  begin no-stack slab-count 0> while no-pop no-step ok-then? 0= if no-none exit then
    if outcome-ok no-none exit then repeat
  no-vals slab-pop true outcome-ok ;
: lf-meta-eval-nat ( e -- n flag outcome )
  no-stack slab-clear no-vals slab-clear
  no-push dup ok? if drop no-run else no-none then ;

\ ---- isOffset? (Offset.lean:89), one layer at a time from e with the
\ offset k so far (lf-meta-offset-step): Nat.succ a, and Nat.add a b
\ with b's value, go on with a; so do Add.add and HAdd.hAdd whose
\ instance is Nat's node for node; with any other instance
\ matchesInstance (isDefEq at instances transparency one depth deeper)
\ decides: lf-off-ask, lf-meta-offset-inst giving the instance and Nat's
\ to test it against and lf-meta-offset-add taking the layer once they
\ match. An addend without a value ends the walk at its addition. A
\ failure gives -1 0 lf-off-none.
0 constant lf-off-none  1 constant lf-off-more  2 constant lf-off-ask
: no-want ( n -- inst outcome ) 4 = if s" instAddNat" 0 no-const else no-inst-hadd then ;
: no-inst-arg ( e n -- arg ) dup 3 - swap lf-meta-nth-arg ;
: no-inst-n ( e -- n )   \ Add.add 4, HAdd.hAdd 6, else 0
  dup 4 s" Add.add" lf-meta-app-of? if drop 4 exit then
  6 s" HAdd.hAdd" lf-meta-app-of? 6 and ;
: lf-meta-offset-inst ( e -- inst want outcome )
  dup no-inst-n tuck no-inst-arg swap no-want ;
: no-lost ( x y z outcome -- -1 0 code outcome )
  nip nip nip -1 swap 0 swap lf-off-none swap ;
\ The layer's inner term (Nat.succ's argument, a sum's first summand)
\ and k + v; unsupported past a cell.
: no-inner ( e -- a )
  dup lf-meta-succ? if 0 1 lf-meta-nth-arg else lf-meta-args2 drop then ;
: no-more ( e k v -- a k' code outcome )
  no-add2 if swap no-inner swap lf-off-more outcome-ok
  else 0 outcome-unsupported no-lost then ;
: no-addend ( e -- n flag outcome ) lf-meta-args2 nip lf-meta-eval-nat ;
: lf-meta-offset-add ( e k -- e' k' code outcome )
  over no-addend ok-then2? 0= if 0 swap no-lost exit then
  if no-more else drop lf-off-none outcome-ok then ;
: no-inst-layer ( e k -- e' k' code outcome )
  over lf-meta-offset-inst ok-then2? 0= if 0 swap no-lost exit then
  lf-meta-eqv ok-then? 0= if 0 swap no-lost exit then
  if lf-meta-offset-add else lf-off-ask outcome-ok then ;
: lf-meta-offset-step ( e k -- e' k' code outcome )
  over lf-meta-succ? if 1 no-more exit then
  over 2 s" Nat.add" lf-meta-app-of? if lf-meta-offset-add exit then
  over no-inst-n if no-inst-layer else lf-off-none outcome-ok then ;
\ isOffset? with no isDefEq at hand: an instance to test answers
\ unsupported.
: no-next ( e k -- s k go? outcome )
  lf-meta-offset-step over lf-off-ask = if 2drop 0 outcome-unsupported no-lost then
  ok-then? if lf-off-more = outcome-ok else false swap then ;
: no-walk ( e k -- s k outcome )
  begin no-next ok-then? 0= if exit then 0= until outcome-ok ;
: lf-meta-offset ( e -- s k flag outcome )
  0 no-next ok-then? 0= if false swap exit then
  if no-walk dup ok? swap else false outcome-ok then ;

\ ---- mkOffset.
: lf-meta-mk-offset ( e k -- e' outcome )
  dup 0= if drop outcome-ok exit then
  over lf-meta-eval-nat ok-then2? 0= if nip nip no-result exit then
  swap 0= and if nip lf-meta-nat-lit exit then
  lf-meta-nat-lit ['] no-add ok-apply2 ;

\ ---- reduceRec's clean-up of a major premise (WHNF.lean:247-248, plan S2
\ merge B): toCtorIfLit (23) and cleanupNatOffsetMajor (216).
\ mkNatSucc: Nat.succ e.
: no-succ ( e -- t outcome )
  s" Nat.succ" 0 no-const ok-then? if swap outcome-ok no-app else nip no-result then ;
: no-lit-ctor ( lit -- e outcome )
  dup lf-lit-small? 0= if drop outcome-unsupported no-result exit then
  lf-lit-cell ?dup 0= if s" Nat.zero" 0 no-const exit then
  1- no-lit ['] no-succ ok-apply ;
: lf-meta-ctor-if-lit ( e -- e' outcome )
  dup lf-lit-leaf? if no-lit-ctor else outcome-ok then ;
: no-plus ( s k -- t outcome )
  lf-meta-nat-lit ['] no-add ok-apply2 ;
: no-cleanup ( s k -- e' outcome )
  ?dup 0= if outcome-ok exit then
  1- ?dup if no-plus ok-then? 0= if no-result exit then then no-succ ;
\ isOffset? none leaves (e, 0) (lf-meta-offset), which no-cleanup keeps.
: lf-meta-cleanup-offset ( e -- e' outcome )
  lf-meta-offset ok-then3? if drop no-cleanup else no-result then ;

base !   \ the BASE this file was loaded with
