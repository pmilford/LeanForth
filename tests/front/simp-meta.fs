\ Unit tests of the Meta words simp's first slice adds (plan row FE9,
\ slice SL1a-1 of docs/design/TACTIC_SIMP.md), over the simp slice and its
\ elaboration data, by the classes of docs/development/TEST_COVERAGE_REVIEW.md:
\ meta-config.fs's whnfCore settings and simp's three scopes (each value,
\ restored on both paths, a THROW included; withInferTypeConfig's
\ defaults); whnf.fs reading zetaDelta, iota, proj, zeta and beta;
\ discr-keys.fs's head-only paths and match keys; discr-tree.fs's
\ lf-dtree-match and lf-dtree-match-extra (a prefix with its extra
\ count, the star root again, none for an empty tree); meta-must.fs's
\ lf-with-new-depth; fun-info.fs's dependency facts; congr-thms.fs's
\ kinds (Eq, HAdd.hAdd, ite's subsingleton instance) and its refusals
\ (isInstance refused: no kind);
\ app-builder.fs's shortcuts; a heap sweep of the kinds (full or the same
\ answer, never another). Nothing here accepts a theorem.
include ../support/heap-watch.fs
require ../support/tester.fs
require ../support/meta-sweeps.fs
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/simp-slice.ndjson" true lfc-library-open -> outcome-ok }T
lf-author-begin
T{ s" tests/front/simp-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
: made ( x outcome -- x ) ok? 0= abort" simp-meta: not made" ;
: nat ( -- t ) s" Nat" lf-mk-const0 ;
: prop ( -- t ) 0 lf-term-symbolic-sort lf-made! ;
: binder ( type c-addr u -- fvar )
  lfa-intern swap lf-lctx-local made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
: code1 ( x xt -- code ) catch dup if nip then ;
nat s" n" binder constant n0
prop s" p" binder constant p0   p0 s" h" binder constant h0

\ ---- 1. Settings: 0 is Lean's default; each scope's values; restored.
: seen ( -- mode proj iota? zeta-delta? )
  lf-defeq-mode lf-meta-proj lf-meta-no-iota lf-meta-on? lf-meta-no-zeta-delta lf-meta-on? ;
T{ lf-meta-proj lf-meta-no-iota lf-meta-on? lf-meta-settings lf-meta-defaults -> lf-proj-delta true 0 }T
T{ lf-defeq-elab lf-meta-no-iota or lf-meta-defaults -> lf-defeq-elab }T
T{ ' seen lf-with-simp-keys -> lf-tr-reducible lf-proj-no false false }T
T{ ' seen lf-with-simp-index -> lf-tr-reducible lf-proj-no true false }T
T{ ' seen lf-with-simp-meta -> lf-tr-reducible lf-proj-delta true false }T
: fl ( -- flags ) lf-defeq-flags ;
T{ ' fl lf-with-simp-keys lf-meta-defaults -> lf-meta-default }T
T{ ' fl lf-with-simp-meta lf-meta-defaults -> lf-defeq-flags lf-meta-defaults }T
T{ lf-meta-config ' seen lf-with-simp-keys 2drop 2drop lf-meta-config d= -> true }T
\ The hints' keys (simp batch 5 B): reducible, proj := no, iota off,
\ zetaDelta on, Lean's default flags (hints on), whatever was in force;
\ given back after, a throw too. lf-meta-no-hints is no whnfCore
\ setting (lf-meta-defaults keeps it).
T{ ' seen lf-with-hint-keys ' fl lf-with-hint-keys lf-meta-defaults
   -> lf-tr-reducible lf-proj-no false true lf-meta-default }T
T{ lf-defeq-elab lf-meta-no-hints or lf-defeq-flags! ' fl lf-with-hint-keys lf-meta-no-hints and
   lf-defeq-flags lf-meta-no-hints and 0<> lf-defeq-elab lf-defeq-flags! -> 0 true }T
T{ lf-meta-no-hints lf-meta-defaults lf-meta-no-hints lf-meta-settings and -> lf-meta-no-hints 0 }T
\ isDefEqStuckEx off under the hints' keys, as Lean's withConfigWithKey
\ (a whole Config): getMatch never throws stuck (defeq.fs, de-hint-none?).
T{ lf-defeq-elab lf-defeq-stuck or lf-defeq-flags! ' fl lf-with-hint-keys lf-defeq-stuck and
   lf-defeq-elab lf-defeq-flags! -> 0 }T
: boom ( -- ) 7 throw ;
: after-boom ( -- flag code )
  lf-meta-config ['] boom ['] lf-with-simp-index catch nip >r lf-meta-config d= r> ;
T{ after-boom -> true 7 }T
: hint-boom ( -- flag code )
  lf-meta-config ['] boom ['] lf-with-hint-keys catch nip >r lf-meta-config d= r> ;
T{ hint-boom -> true 7 }T
\ Each proj kind round-trips through the flags.
: proj-as ( kind -- kind' ) mcfg-proj-bits lf-tr-default ['] lf-meta-proj -rot lf-meta-with ;
T{ lf-proj-no proj-as lf-proj-yes proj-as lf-proj-delta proj-as lf-proj-delta-i proj-as
   -> lf-proj-no lf-proj-yes lf-proj-delta lf-proj-delta-i }T

\ ---- 2. whnf.fs: zetaDelta off keeps a let variable; zeta and beta off
\ answer unsupported; iota off keeps a recursor; inferType at defaults.
: let-binder ( type value c-addr u -- fvar )
  lfa-intern -rot lf-lctx-let made tuck swap 0 lf-local-new made
  lf-mctx-view swap lf-view-push made lf-mctx-view! ;
nat n0 s" x" let-binder constant x0
: core ( e -- e' outcome ) lf-whnf-core ;
: meta-core ( e -- e' outcome ) ['] core lf-with-simp-meta ;
T{ x0 core x0 meta-core -> n0 outcome-ok x0 outcome-ok }T
T{ x0 ' core lf-with-simp-keys -> x0 outcome-ok }T
: with-bits ( e bits -- e' outcome ) ['] core swap lf-tr-default lf-meta-with ;
: lam-n ( -- e ) nat n0 lf-term-lam lf-made! ;
T{ lam-n n0 lf-mk-app lf-meta-no-beta with-bits nip lam-n n0 lf-mk-app core
   -> outcome-unsupported n0 outcome-ok }T
create xs0 x0 ,
: let-n ( -- e ) x0 xs0 1 lf-mk-let-fvars ;   \ let x : Nat := n; x
T{ let-n lf-meta-no-zeta with-bits nip let-n core -> outcome-unsupported n0 outcome-ok }T
: zero ( -- e ) s" Nat.zero" lf-mk-const0 ;
\ @Eq.rec Nat n (fun _ _ => Nat) n n (Eq.refl n): iota gives the minor n.
: motive ( -- e ) nat n0 n0 lf-mk-eq nat lf-term-lam lf-made! lf-term-lam lf-made! ;
: rec-z ( -- e )
  s" Eq.rec" 0 0 2 lf-mk-const nat lf-mk-app n0 lf-mk-app motive lf-mk-app
  n0 lf-mk-app n0 lf-mk-app n0 lf-mk-eq-refl lf-mk-app ;
\ (Eq is K-like: with iota on, toCtorWhenK is not ported, unsupported;
\ with iota off the recursor is not looked at.)
T{ rec-z core nip rec-z dup lf-meta-no-iota with-bits -rot =
   -> outcome-unsupported outcome-ok true }T
T{ x0 ' lf-infer lf-with-simp-keys swap s" Nat" lf-meta-const-named? -> outcome-ok true }T
\ Review of 2026-11-25, low 1. withInferTypeConfig: inside lf-infer the
\ settings are the defaults, so g n infers with g : T, the let T := Nat
\ -> Nat unfolded by zetaDelta (infer-at-defaults); after it simp's are
\ in force again (infer-restore).
: type0 ( -- t ) 1 lf-term-symbolic-sort lf-made! ;
type0 nat nat lf-term-pi lf-made! s" T" let-binder constant t0
t0 s" g" binder constant g0
: infer-flags ( -- type outcome flags ) g0 n0 lf-mk-app lf-infer lf-defeq-flags ;
T{ ' infer-flags lf-with-simp-index lf-meta-no-zeta-delta and 0<> swap rot
   s" Nat" lf-meta-const-named? -> true outcome-ok true }T
\ withImplicitConfig: defeq compares a postponed implicit argument at the
\ defaults, so @Eq U y y =?= @Eq Nat y y with the let U := Nat
\ (defeq-flags-dropped).
type0 nat s" U" let-binder constant u0   u0 s" y" binder constant y0
: eq-nat-y ( -- e ) n0 n0 lf-mk-eq lf-term-first@ lf-term-first@ y0 lf-mk-app y0 lf-mk-app ;
: implicit-dq ( -- flag outcome ) y0 y0 lf-mk-eq eq-nat-y lf-meta-defeq ;
T{ ' implicit-dq lf-with-simp-meta -> true outcome-ok }T

\ ---- 3. Keys: head-only paths, match keys.
: eq-nn ( -- e ) n0 n0 lf-mk-eq ;
: path-run ( e xt -- n star? ) execute made swap 1+ elab-key-star? ;
: full-path ( -- n star? ) eq-nn ['] lf-dt-path ['] path-run lf-dt-scoped ;
: head-path ( -- n star? ) eq-nn ['] lf-dt-path-head ['] path-run lf-dt-scoped ;
: path-in ( e xt -- n star? ) ['] path-run lf-dt-scoped ;
T{ eq-nn ' lf-dt-path path-in eq-nn ' lf-dt-path-head path-in -> 4 false 4 true }T
nat mv-natural lf-mvar-new made constant m0
: key-star? ( e xt -- flag ) >r true lf-dt-nil r> execute made drop elab-key-star? ;
: key-in ( e xt -- flag ) ['] key-star? lf-dt-scoped ;
T{ m0 ' lf-dt-key key-in m0 ' lf-dt-match-key key-in -> true false }T

\ ---- 4. getMatch and getMatchWithExtra on a tree: eq_n's head-only keys
\ under value 1 match any Eq; Nat.succ's keys under value 2 match
\ Nat.succ n as a prefix with one extra argument.
create tree /dtree allot   tree /dtree erase
create outs /slab allot   1 cells 1000 outs slab-init drop
: put ( e v -- ) swap lf-dt-path-head made rot tree lf-dtree-insert ok? 0= abort" not put" ;
: succ ( -- e ) s" Nat.succ" lf-mk-const0 ;
T{ outs slab-clear eq-nn tree outs lf-dtree-match outs slab-count -> outcome-ok 0 }T
T{ tree lf-dtree-ready -> outcome-ok }T
T{ eq-nn 1 put succ 2 put -> }T
: out@ ( i -- x ) outs slab-at @ ;
T{ outs slab-clear m0 m0 lf-mk-eq tree outs lf-dtree-match outs slab-count 0 out@ -> outcome-ok 1 1 }T
T{ outs slab-clear succ n0 lf-mk-app tree outs lf-dtree-match outs slab-count -> outcome-ok 0 }T
T{ outs slab-clear succ n0 lf-mk-app tree outs lf-dtree-match-extra outs slab-count 0 out@ 1 out@
   -> outcome-ok 2 2 1 }T
T{ outs slab-clear eq-nn tree outs lf-dtree-match-extra outs slab-count 0 out@ 1 out@
   -> outcome-ok 2 1 0 }T
T{ succ n0 lf-mk-app tree outs ' lf-dt-get-match-extra code1 -> 0 }T

\ ---- 5. withNewMCtxDepth: one deeper inside, put back on both paths.
T{ ' lf-mctx-depth lf-with-new-depth lf-mctx-depth - -> 1 }T
T{ lf-mctx-depth ' boom ' lf-with-new-depth catch nip swap lf-mctx-depth = -> 7 true }T

\ ---- 6. Dependency facts and congruence kinds.
\ Constants at new level metavariables: Sort ?u is no Prop, as Lean's
\ getFunInfo sees a polymorphic constant.
: fresh ( c-addr u -- f ) lfa-intern lf-menv-find made lf-meta-const-fresh made ;
: eq-c ( -- f ) s" Eq" fresh ;
T{ eq-c 63 lf-meta-fun-deps 0 lf-param-back-deps 1 lf-param-back-deps 2 lf-param-back-deps
   -> 3 outcome-ok 0 1 1 }T
T{ 0 lf-param-fwd-deps? 1 lf-param-fwd-deps? lf-fun-result-deps 0 lf-param-head -> true false 0 0 }T
: kinds ( n -- k0 .. kn-1 ) 0 ?do i lf-congr-kind loop ;
T{ eq-c lf-congr-simp-kinds 3 kinds 3 lf-congr-plain?
   -> 3 outcome-ok lf-ck-fixed lf-ck-eq lf-ck-eq true }T
: hadd ( -- f ) s" HAdd.hAdd" 0 0 0 3 lf-mk-const ;
T{ hadd lf-congr-simp-kinds nip 6 kinds 6 lf-congr-plain?
   -> outcome-ok lf-ck-fixed lf-ck-fixed lf-ck-fixed lf-ck-fixed lf-ck-eq lf-ck-eq true }T
: ite-c ( -- f ) s" ite" fresh ;
T{ ite-c lf-congr-simp-kinds 5 kinds 5 lf-congr-plain?
   -> 5 outcome-ok lf-ck-fixed lf-ck-eq lf-ck-subsingleton lf-ck-eq lf-ck-eq false }T
\ A function of no parameters; a non-term is invalid, never kinds.
T{ n0 lf-congr-simp-kinds -> 0 outcome-ok }T
\ Every heap allocation refused in turn: full or Eq's three kinds.
: kinds-pass ( e -- n outcome ) lf-congr-simp-kinds ;
T{ eq-c ' kinds-pass heap-sweep nip -> 0 }T

\ ---- 7. Builders: the shortcuts give h back; congrFun of Eq.refl.
T{ h0 lf-mk-eq-true dup 2 s" eq_true" lf-meta-app-of? swap lf-mk-of-eq-true -> true h0 }T
p0 s" True" lf-mk-const0 lf-mk-eq s" hq" binder constant hq0
T{ hq0 lf-mk-of-eq-true 2 s" of_eq_true" lf-meta-app-of? -> true }T
\ mkAppM's mismatch (h : p is no p = True, no ¬p): rejected, thrown.
T{ h0 ' lf-mk-of-eq-true code1 h0 ' lf-mk-eq-false code1 -> -4204 -4204 }T
: refl-f ( -- h ) succ lf-mk-eq-refl ;
T{ refl-f n0 lf-mk-congr-fun lf-term-second@ succ n0 lf-mk-app lf-meta-eqv -> true outcome-ok }T
T{ h0 n0 ' lf-mk-congr-fun catch nip nip 0<> -> true }T
T{ refl-f n0 lf-mk-eq-refl lf-mk-congr 2 s" Eq.refl" lf-meta-app-of? -> true }T

\ ---- 8. Each remaining branch (make cover-changed, 2026-11-25).
\ mkCongr: h2 refl gives mkCongrFun of h1 (hq : p = True, no function:
\ rejected); neither refl unsupported; the shortcuts of mkEqTrue and
\ mkEqFalse.
: refl-n ( -- h ) n0 lf-mk-eq-refl ;
T{ refl-f refl-n lf-mk-congr 2 s" Eq.refl" lf-meta-app-of? -> true }T
T{ hq0 refl-n ' lf-mk-congr catch nip nip hq0 hq0 ' lf-mk-congr catch nip nip -> -4204 -4205 }T
T{ hq0 lf-mk-of-eq-true lf-mk-eq-true -> hq0 }T
: not-p-false ( -- h ) s" of_eq_false" lf-mk-const0 p0 lf-mk-app h0 lf-mk-app ;
T{ not-p-false lf-mk-eq-false -> h0 }T
\ A proof parameter is cast: of_eq_true {p} (h : p = True) : p.
: oet ( -- f ) s" of_eq_true" lf-mk-const0 ;
T{ oet lf-congr-simp-kinds 2 kinds 2 lf-congr-plain? -> 2 outcome-ok lf-ck-fixed lf-ck-cast false }T
\ More than 62 parameters: unsupported, never kinds.
: big-pi ( -- t ) nat 63 0 do nat swap lf-term-pi lf-made! loop ;
big-pi s" big" binder constant big0
T{ big0 lf-congr-simp-kinds nip -> outcome-unsupported }T
\ A let at an application's head under zeta off: unsupported.
T{ let-n n0 lf-mk-app lf-meta-no-zeta with-bits nip -> outcome-unsupported }T
\ match-extra on an application whose root key is other (a metavariable
\ head): no prefix tried; getMatch's throwing face.
T{ outs slab-clear m0 n0 lf-mk-app tree outs lf-dtree-match-extra outs slab-count -> outcome-ok 0 }T
T{ succ n0 lf-mk-app tree outs ' lf-dt-get-match code1 -> 0 }T
\ @id Nat n: a constant head no root has (Eq's and Nat.succ's differ in
\ their declaration): no prefix may match, none.
: id-n ( -- e ) s" id" 0 lf-mk-const1 nat lf-mk-app n0 lf-mk-app ;
T{ outs slab-clear id-n tree outs lf-dtree-match-extra outs slab-count -> outcome-ok 0 }T
\ Every heap allocation of a match-extra query and of the kinds refused
\ in turn, the slabs they claim given back first: full or the answer.
: simp-slabs-anew ( -- )
  dk-cells sweep-slab-anew dk-args sweep-slab-anew dk-kinds sweep-slab-anew
  fi-params sweep-slab-anew fi-deps sweep-slab-anew ck-kinds sweep-slab-anew
  dts sweep-slab-anew outs slab-clear ;
' simp-slabs-anew sweep-slabs-xt !
: mx ( e -- n outcome ) outs slab-clear tree outs lf-dtree-match-extra outs slab-count swap ;
T{ succ n0 lf-mk-app ' mx heap-sweep nip -> 0 }T
T{ eq-c ' kinds-pass heap-sweep nip -> 0 }T
\ A projection n.0 under proj := no stays at once; under yes its
\ structure goes through whnfCore (n, no constructor: it stays).
n0 s" Nat" lfa-intern 0 lf-proj-of made constant pj0
T{ pj0 lf-proj-no mcfg-proj-bits with-bits pj0 lf-proj-yes mcfg-proj-bits with-bits
   -> pj0 outcome-ok pj0 outcome-ok }T
\ A type whose head past the pis is a lambda: undecided, -1.
T{ lam-n n0 lf-mk-app fi-head-name -> -1 }T
\ isInstance's head-name facts (fun-info.fs) one by one, under an
\ implicit binder: Nat no class, so no instance; id, a definition that
\ whnf with reducible transparency leaves (isClassExpensive?), no class;
\ DecidableEq (reducible) and the matcher Nat.decEq.match_1, which it
\ unfolds, undecided; Decidable a class, an instance; an undecided
\ head (-1) unsupported, none (0) no instance; a name no declaration has
\ no kind and no class. Under an explicit binder a class is no instance
\ (FunInfo.lean:111); under an inst-implicit one Nat is none. A class
\ under a constructor (getClassSubobjectMask?, SL2) is unsupported
\ (congr-thms.fs).
: nm ( c-addr u -- name ) lfa-intern ;
: imp? ( name -- flag outcome ) lf-binder-implicit swap lf-kind-instance? ;
T{ s" Nat" nm imp? s" id" nm imp? -> false outcome-ok false outcome-ok }T
T{ s" DecidableEq" nm imp? s" Nat.decEq.match_1" nm imp?
   -> false outcome-unsupported false outcome-unsupported }T
T{ s" Decidable" nm imp? -1 imp? 0 imp? -> true outcome-ok false outcome-unsupported false outcome-ok }T
T{ s" No.such.name" nm dup lf-name-decl-kind swap imp? -> -1 false outcome-ok }T
T{ lf-binder-default s" Decidable" nm lf-kind-instance? lf-binder-instance s" Nat" nm lf-kind-instance?
   -> false outcome-ok false outcome-ok }T
T{ true cks cks-ctor ! true ck-subobject false ck-subobject false cks cks-ctor !
   -> false outcome-unsupported false outcome-ok }T
T{ true ck-subobject -> true outcome-ok }T
\ On ite's facts with its instance's head changed: undecided (-1)
\ refused; id, no class (above), so eq, while isDecInst, whose whnf runs
\ at the ambient transparency, refuses it; Decidable with no eq parameter
\ before it fixed.
T{ ite-c lf-congr-simp-kinds -> 5 outcome-ok }T
: param-head! ( name i -- ) fi-deps slab-at cell+ ! ;
T{ -1 2 param-head! 2 ck-instance? s" id" nm 2 param-head! 2 ck-plain-kind 2 ck-inst-kind
   -> false outcome-unsupported lf-ck-eq outcome-ok -1 outcome-unsupported }T
T{ s" Decidable" nm 2 param-head! lf-ck-fixed 1 ck-kind! 2 ck-inst-kind -> lf-ck-fixed outcome-ok }T
\ isInstance refused gives no kind, never eq: an undecided head, and an
\ instance parameter of a constructor (getClassSubobjectMask?, SL2).
T{ -1 2 param-head! 2 ck-plain-kind -> -1 outcome-unsupported }T
T{ s" Decidable" nm 2 param-head! true cks cks-ctor ! 2 ck-plain-kind false cks cks-ctor !
   -> -1 outcome-unsupported }T
\ R5 on a constant of the slice (simp batch 2, task C): getFunInfo of
\ List.getElem_drop, {α : Type u_1} {xs : List α} {i j : Nat}
\ {h : j < (List.drop i xs).length}. h's type has at its head LT.lt, a
\ definition (a projection function) of semireducible status, which whnf
\ with reducible transparency leaves: the data records no class of it
\ (lf-menv-class?, as of id), fi-not-class finds it no reducible
\ definition, matcher or auxiliary recursor, so no class and no instance;
\ the four before it (Sort, List, Nat, Nat) no instance either. Pinned
\ Lean 4.35.0 agrees: getFunInfo (List.getElem_drop.{0}) gives the five
\ parameters implicit, isInstance false, isProp true for h alone;
\ getReducibilityStatus LT.lt is semireducible and isClass LT.lt false.
: gd-c ( -- f ) s" List.getElem_drop" fresh ;
: inst-at ( i -- kind prop? flag outcome ) dup lf-meta-param rot lf-param-instance? ;
T{ s" LT.lt" nm lf-menv-class? s" id" nm lf-menv-class? s" LT.lt" nm lf-name-decl-kind
   -> false false lf-kind-definition }T
T{ gd-c 5 lf-meta-fun-deps 4 inst-at
   -> 5 outcome-ok lf-binder-implicit true false outcome-ok }T
: plain-implicit? ( kind prop? flag outcome -- flag )
  outcome-ok = swap 0= and swap 0= and swap lf-binder-implicit = and ;
T{ 0 inst-at plain-implicit? 1 inst-at plain-implicit? 2 inst-at plain-implicit?
   3 inst-at plain-implicit? -> true true true true }T
T{ 4 lf-param-head s" LT.lt" nm = 1 lf-param-head s" List" nm = -> true true }T

\ ---- 7. getFunInfo exact (simp batch 4, task F), each against pinned Lean
\ 4.35.0's getFunInfo and getCongrSimpKinds of the same constant (run
\ 2026-12-10 with fresh level metavariables).
\ Coeffs.ofList (xs : List Int) : Coeffs: the telescope's whnf at default
\ (FunInfo.lean:77-79) unfolds Coeffs to List Int, no pi, and ends at
\ Coeffs as it was: one explicit parameter, no Prop, resultDeps none,
\ kinds eq (Lean: m=1, default, result #[], kinds #[eq]).
: cof-c ( -- f ) s" Lean.Omega.Coeffs.ofList" fresh ;
T{ cof-c 63 lf-meta-fun-deps 0 lf-meta-param lf-fun-result-deps
   -> 1 outcome-ok lf-binder-default false 0 }T
T{ fi-state fi-rest @ lf-meta-head-name swap s" Lean.Omega.Coeffs" nm = -> true true }T
T{ cof-c lf-congr-simp-kinds 1 kinds cof-c 63 lf-meta-fun-info -> 1 outcome-ok lf-ck-eq 1 outcome-ok }T
\ Membership.mem {α : outParam (Type u)} {γ} [Membership α γ] (coll : γ)
\ (a : α): isProp of a is whnfD of outParam (Type u), Sort (u+1), no Prop
\ (InferType.lean:323-332); kinds fixed fixed fixed eq eq, as Lean's.
: mem-c ( -- f ) s" Membership.mem" fresh ;
T{ mem-c 63 lf-meta-fun-deps 4 lf-meta-param 2 lf-meta-param 4 lf-param-back-deps
   -> 5 outcome-ok lf-binder-default false lf-binder-instance false 1 }T
T{ 2 lf-param-instance? 0 lf-param-fwd-deps? 4 lf-param-fwd-deps? -> true outcome-ok true false }T
T{ mem-c lf-congr-simp-kinds 5 kinds
   -> 5 outcome-ok lf-ck-fixed lf-ck-fixed lf-ck-fixed lf-ck-eq lf-ck-eq }T
\ isProp through whnfD where whnfCore stops at a definition: x : outParam
\ Prop is a proof (Lean: true).
s" outParam" fresh prop lf-mk-app s" x" binder constant x0
T{ x0 lf-meta-is-prop -> true outcome-ok }T
\ A type in Sort's legacy numeric form is refused, its level not read.
0 lf-term-sort drop s" xs" binder constant xs0
T{ xs0 lf-meta-is-prop -> false outcome-unsupported }T
\ isProp's whnfD fixes default transparency whatever the ambient one
\ (InferType.lean:329): b : Id Prop is a proof under reducible
\ transparency too, as simp, the discrimination keys and by-cases ask
\ (Lean: true).
s" Id" fresh prop lf-mk-app s" b" binder constant b0
T{ b0 ' lf-meta-is-prop lf-with-reducible -> true outcome-ok }T
\ GetElem?.getElem? [GetElem? coll idx elem valid]: valid, a function at
\ an out-parameter position, is a higher-order out-parameter (Lean:
\ ho=true on parameter 3). Simp's facts do not read it (its kinds fixed
\ x5, eq, eq, as Lean's); the unifier's getFunInfoNArgs gives the flags
\ as data (simp batch 5, task C), and without the instance parameter (4
\ parameters) there is none. Pinned Lean 4.35.0's getFunInfo (run
\ 2026-12-10): getElem? ho on 3 alone, dependsOn on none (self, entered
\ before its own flag, depends on none); GetElem.getElem ho on 3, h :
\ valid xs i (parameter 7) dependsOn.
: ge-c ( -- f ) s" GetElem?.getElem?" fresh ;
T{ ge-c 63 lf-meta-fun-deps 4 lf-param-instance? lf-fun-result-deps
   -> 7 outcome-ok true outcome-ok 4 }T
T{ ge-c lf-congr-simp-kinds 7 kinds
   -> 7 outcome-ok lf-ck-fixed lf-ck-fixed lf-ck-fixed lf-ck-fixed lf-ck-fixed lf-ck-eq lf-ck-eq }T
: ho-bit ( i -- bit-ho bit-dep )
  1 over lshift over lf-param-ho? over and rot lf-param-ho-dep? rot and ;
: ho-flags ( m outcome -- m outcome mask-ho mask-dep )
  0 0 2over drop 0 ?do i ho-bit rot or >r or r> loop ;
T{ ge-c 7 lf-meta-fun-info ho-flags ge-c 4 lf-meta-fun-info ho-flags
   -> 7 outcome-ok 8 0 4 outcome-ok 0 0 }T
T{ s" GetElem.getElem" fresh 8 lf-meta-fun-info ho-flags -> 8 outcome-ok 8 128 }T
\ lf-meta-fun-deps does not run the test: its flags read false.
T{ ge-c 63 lf-meta-fun-deps ho-flags -> 7 outcome-ok 0 0 }T
\ Each heap claim of GetElem.getElem's scan refused in turn (the
\ dependsOn walk of h's type among them): full, or the same m and flags.
: ho-code ( m outcome ho dep -- x outcome ) 8 lshift or 8 lshift rot or swap ;
: gg-info ( f -- x outcome ) 8 lf-meta-fun-info dup ok? if ho-flags ho-code then ;
T{ s" GetElem.getElem" fresh dup gg-info rot ' gg-info heap-sweep swept?
   -> 8 32776 8 lshift or outcome-ok true }T
\ Bind.bind {m : Type u -> Type v} [Bind m]: m is a function, but Bind
\ has no out-parameters (as List.scanlM's [Monad m]): no flag, so the
\ unifier's facts too (Lean: m=6, ho false everywhere).
T{ s" Bind.bind" fresh 6 lf-meta-fun-info 1 lf-meta-param -> 6 outcome-ok lf-binder-instance false }T
\ h : Not p under reducible transparency: getFunInfo's whnf runs at least
\ at default, so Not p unfolds to p -> False, a pi whnf made, whose
\ binder kind LeanForth refuses to read from a store copy (Lean: m=1);
\ with no parameter asked for there is no whnf (Lean: m=0).
s" Not" fresh p0 lf-mk-app s" hn" binder constant hn0
: hn-deps ( n -- m outcome ) hn0 swap lf-meta-fun-deps ;
T{ 63 ' hn-deps lf-with-reducible nip 0 ' hn-deps lf-with-reducible -> outcome-unsupported 0 outcome-ok }T
T{ hn0 63 ' lf-meta-fun-info lf-with-reducible nip -> outcome-unsupported }T
\ A local function's kinds from its type's binder entries (simp batch 6,
\ task A1): f : {a : Prop} -> (b : a) -> Prop, both binders named. In an
\ authoring run (this file's lf-author-begin: the store shares no node)
\ each entry is its own binder's: implicit, then explicit, b a proof
\ (Lean: getFunInfo of a local reads its type's binderInfo,
\ FunInfo.lean:111, 115). While the store shares nodes an entry may be
\ another binder's: unsupported, nothing read. An unnamed binder reads
\ explicit in both.
: kind-named ( t c-addr u kind -- t ) >r lfa-intern r> 2 pick -rot lf-pres-binder! made ;
: shared ( xt -- ) true lf-term-sharing! catch false lf-term-sharing! throw ;
prop 0 lf-term-bvar lf-made! prop lf-term-pi lf-made! s" b" lf-binder-default kind-named
prop swap lf-term-pi lf-made! s" a" lf-binder-implicit kind-named s" f" binder constant lf0
: lf0-kinds ( -- m outcome k0 p0 k1 p1 ) lf0 2 lf-meta-fun-info 0 lf-meta-param 1 lf-meta-param ;
T{ lf0-kinds -> 2 outcome-ok lf-binder-implicit false lf-binder-default true }T
: lf0-info ( -- outcome ) lf0 2 lf-meta-fun-info nip ;
T{ ' lf0-info shared lf-term-sharing? -> outcome-unsupported false }T
nat prop lf-term-pi lf-made! s" g" binder constant lg0
: lg0-kind ( -- outcome kind ) lg0 1 lf-meta-fun-info nip 0 lf-meta-param drop ;
T{ lg0-kind ' lg0-kind shared -> outcome-ok lf-binder-default outcome-ok lf-binder-default }T
\ An instance binder's entry, the kind that changes simp's congruence
\ (review F3): f : (p : Prop) -> [Decidable p] -> Bool, sharing off:
\ kinds explicit and instance, neither a proof; congruence kinds eq and
\ subsingletonInst. Pinned Lean 4.35.0's getFunInfo and getCongrSimpKinds
\ of the same local (2026-12-11): binderInfo default, instImplicit, isProp
\ false, false; kinds #[eq, subsingletonInst].
s" Decidable" lf-mk-const0 0 lf-term-bvar lf-made! lf-mk-app s" Bool" lf-mk-const0
lf-term-pi lf-made! s" inst" lf-binder-instance kind-named
prop swap lf-term-pi lf-made! s" p" lf-binder-default kind-named s" f" binder constant ld0
: ld0-kinds ( -- m outcome k0 p0 k1 p1 ) ld0 2 lf-meta-fun-info 0 lf-meta-param 1 lf-meta-param ;
T{ ld0-kinds -> 2 outcome-ok lf-binder-default false lf-binder-instance false }T
T{ ld0 lf-congr-simp-kinds 2 kinds -> 2 outcome-ok lf-ck-eq lf-ck-subsingleton }T
\ A constant's kinds come from its declaration in both states, never from
\ its decoded type's nodes: Bind.bind's [Bind m] an instance while the
\ store shares nodes too.
: bind-kind ( -- m outcome kind ) s" Bind.bind" fresh 6 lf-meta-fun-info 1 lf-meta-param drop ;
T{ ' bind-kind shared -> 6 outcome-ok lf-binder-instance }T

\ ---- 8b. isDefEqArgs compares the higher-order out-parameters last
\ (ExprDefEq.lean:377-379, 466-470; simp batch 5, task C), on the
\ constructor GetElem?.mk (no delta) {coll idx elem valid}
\ [toGetElem : GetElem coll idx elem valid] (getElem? getElem!): valid
\ (3) is ho (pinned Lean 4.35.0's getFunInfo, 2026-12-10), so it comes
\ after the instance (4, postponedImplicit). Made observable: the
\ instance pair answers unsupported (?k a against ?k b, ?k : p -> Prop
\ under a binder whose kind fun-info cannot read while the store shares
\ nodes: getFunInfoNArgs) and
\ the valid pair false (two other free variables): Lean's order meets the
\ refusal first, the parameters' order would answer false. With the
\ instances equal the valid pair is compared: false, or ?w := v1.
s" List" fresh nat lf-mk-app constant ln0
ln0 nat prop lf-term-pi lf-made! lf-term-pi lf-made! constant vty
vty s" v1" binder constant v1   vty s" v2" binder constant v2
p0 prop lf-term-pi lf-made! dup 0 lf-binder-implicit lf-pres-binder! drop
  mv-natural lf-mvar-new made constant ?k
?k h0 lf-mk-app constant ka   ?k n0 lf-mk-app constant kb
s" GetElem?.mk" fresh constant gmk
: gmk-app ( v inst -- e )
  >r >r gmk ln0 lf-mk-app nat lf-mk-app nat lf-mk-app r> lf-mk-app r> lf-mk-app
  n0 lf-mk-app n0 lf-mk-app ;
: gmk-dq ( v1 i1 v2 i2 -- flag outcome ) gmk-app >r gmk-app r> lf-meta-defeq ;
: why= ( c-addr u -- flag ) lf-defeq-why compare 0= ;
T{ v1 ka v2 kb ' gmk-dq shared s" getFunInfoNArgs" why= -> false outcome-unsupported true }T
T{ v1 ka v2 ka gmk-dq v1 ka v1 ka gmk-dq -> false outcome-ok true outcome-ok }T
vty mv-natural lf-mvar-new made constant ?w
T{ ?w ka v1 ka gmk-dq ?w lf-instantiate-mvars made v1 = -> true outcome-ok true }T
\ The messy flag isDefEqArgs reads: ho or dependsOn (GetElem.getElem's h).
T{ s" GetElem.getElem" fresh 8 lf-meta-fun-info 3 de-messy 7 de-messy 4 de-messy
   -> 8 outcome-ok true true false }T
\ trySynthPending only for a postponed instance argument that is not
\ messy (de-a-synth?, on an activation's cells laid out by hand).
: dpush ( x -- ) de-push drop ;
: synth-cells ( kind messy -- )
  de-cells slab-count df df-x ! 1 dpush 1 dpush n0 dpush n0 dpush swap dpush 0 dpush dpush ;
: synth? ( kind messy -- flag ) synth-cells 0 de-a-synth? de-x de-truncate ;
T{ lf-binder-instance false synth? lf-binder-instance true synth?
   lf-binder-implicit false synth? de-cells slab-count -> true false false 0 }T

\ ---- 9. app-builder.fs's Iff readers and builders and mkCongrFun (simp
\ batch 5 A), over this slice's propext, Iff.of_eq and congrFun.
\ Expr.iff? and Expr.eqOrIff?: an Iff's and an Eq's two sides, none for p.
prop s" q" binder constant q0
: iff-pq ( -- t ) s" Iff" lf-mk-const0 p0 lf-mk-app q0 lf-mk-app ;
T{ iff-pq lf-iff? p0 q0 lf-mk-eq lf-iff? p0 lf-iff? -> p0 q0 true false false }T
T{ iff-pq lf-eq-or-iff? p0 q0 lf-mk-eq lf-eq-or-iff? p0 lf-eq-or-iff? -> p0 q0 true p0 q0 true false }T
\ mkPropExt: propext p q h; mkIffOfEq: Iff.of_eq p q e, and h back out of
\ propext _ _ h (its shortcut); a proof of no Iff or no Eq rejected.
iff-pq s" hi" binder constant hi0   p0 q0 lf-mk-eq s" he" binder constant he0
: app3? ( e c-addr u -- p? q? h ) 2>r dup 3 2r> lf-meta-app-of? drop dup 0 3 lf-meta-nth-arg
  over 1 3 lf-meta-nth-arg rot 2 3 lf-meta-nth-arg ;
T{ hi0 lf-mk-propext s" propext" app3? -> p0 q0 hi0 }T
T{ he0 lf-mk-iff-of-eq s" Iff.of_eq" app3? -> p0 q0 he0 }T
T{ hi0 lf-mk-propext lf-mk-iff-of-eq -> hi0 }T
T{ he0 ' lf-mk-propext code1 hi0 ' lf-mk-iff-of-eq code1 h0 ' lf-mk-propext code1 -> -4204 -4204 -4204 }T
\ mkCongrFun's general build: h : f = g (f g : Nat -> Nat) gives
\ congrFun.{1, 1} Nat (fun x : Nat => Nat) f g h n, β's binder named as
\ the pi's (lf-pi-lam, default kind); a proof of no Eq, or of an Eq of no
\ functions (a = b), rejected (Lean's two errors).
: named-pi ( name-a name-u -- pi )
  nat nat lf-term-pi lf-made! dup 2swap lfa-intern lf-binder-default lf-pres-binder! made ;
s" y" named-pi constant nn
nn s" f" binder constant fa0   nn s" g" binder constant ga0
fa0 ga0 lf-mk-eq s" hfg" binder constant hfg0
: arg6 ( h i -- x ) 6 lf-meta-nth-arg ;
: fun6 ( h -- f g h' a ) dup 2 arg6 swap dup 3 arg6 swap dup 4 arg6 swap 5 arg6 ;
T{ hfg0 n0 lf-mk-congr-fun dup 6 s" congrFun" lf-meta-app-of? swap fun6 -> true fa0 ga0 hfg0 n0 }T
: beta-of ( -- lam ) hfg0 n0 lf-mk-congr-fun 1 arg6 ;
T{ beta-of dup lf-term-lam? swap lf-binder-of rot s" y" lfa-intern = -> true lf-binder-default true true }T
n0 n0 lf-mk-eq s" hnn" binder constant hnn0
T{ hnn0 n0 ' lf-mk-congr-fun catch nip nip h0 n0 ' lf-mk-congr-fun catch nip nip -> -4204 -4204 }T
\ lf-pi-lam over another domain (mkCongrFun''s α) keeps the pi's body
\ and name; an unnamed pi gives an unnamed lambda.
T{ prop nn lf-pi-lam dup lf-term-first@ prop lf-meta-eqv drop swap lf-binder-name s" y" lfa-intern =
   -> true true }T
T{ nat nat nat lf-term-pi lf-made! lf-pi-lam lf-binder-name -> 0 }T
\ Fused: mkCongrFun of congrArg Nat.add e (e : n = m) and k is congrArg
\ of fun x : Nat => Nat.add x k; of congrFun h a (h : f2 = g2, functions
\ of two arguments) and k, congrArg of fun x => x a k.
nat s" m" binder constant m0   n0 m0 lf-mk-eq s" e" binder constant e0
: nat-add ( -- f ) s" Nat.add" lf-mk-const0 ;
: fused-arg ( -- h ) nat-add e0 lf-mk-congr-arg n0 lf-mk-congr-fun ;
: body-of ( h -- body ) 4 arg6 lf-term-second@ ;
T{ fused-arg dup 6 s" congrArg" lf-meta-app-of? swap dup 5 arg6 e0 = swap body-of
   dup lf-term-second@ n0 = swap lf-term-first@ lf-term-second@ lf-term-bvar? -> true true true true }T
nat nn lf-term-pi lf-made! dup s" z" lfa-intern lf-binder-default lf-pres-binder! made constant nnn
nnn s" f2" binder constant f20   nnn s" g2" binder constant g20
f20 g20 lf-mk-eq s" h2" binder constant h20
: fused-fun ( -- h ) h20 n0 lf-mk-congr-fun m0 lf-mk-congr-fun ;
T{ fused-fun dup 6 s" congrArg" lf-meta-app-of? swap dup 5 arg6 h20 = swap body-of
   dup lf-term-second@ m0 = swap lf-term-first@ dup lf-term-second@ n0 = swap lf-term-first@
   lf-term-bvar? -> true true true true true }T
\ mkCongr's second shortcut: h1 with an Eq.refl h2 is mkCongrFun of h1
\ (congrFun; rejected for p = True, no function); neither refl unsupported.
T{ hfg0 n0 lf-mk-eq-refl lf-mk-congr 6 s" congrFun" lf-meta-app-of? -> true }T
\ Eq.trans and congrArg of a proof of no Eq (abl-sides): rejected.
T{ hnn0 h0 ' lf-mk-eq-trans catch nip nip succ h0 ' lf-mk-congr-arg catch nip nip -> -4204 -4204 }T
\ isAppOf Eq.refl at any arity (lf-eq-refl-app?, the builders' shortcut).
T{ n0 lf-mk-eq-refl lf-eq-refl-app? s" Eq.refl" lf-mk-const0 lf-eq-refl-app? h0 lf-eq-refl-app?
   -> true true false }T
\ The builders' shortcuts on it (AppBuilder.lean mkEqSymm, mkEqTrans): the
\ symmetry of Eq.refl a is itself; a transitivity with an Eq.refl side is
\ the other side, nothing inferred.
n0 lf-mk-eq-refl constant refl-n
T{ refl-n lf-mk-eq-symm refl-n = refl-n h0 lf-mk-eq-trans h0 = h0 refl-n lf-mk-eq-trans h0 =
   -> true true true }T

\ ---- 10. removeUnnecessaryCasts (simp batch 6, task A2; Types.lean:
\ 622-645): an argument Eq.rec or Eq.ndrec of six arguments over an
\ Eq.refl proof becomes its fourth argument, again while that is such a
\ cast; a cast over another proof, of another arity or another head is
\ kept, and e itself (the same node) when no argument changes.
: rec6 ( a h c-addr u -- e )
  lf-mk-const0 n0 lf-mk-app n0 lf-mk-app n0 lf-mk-app rot lf-mk-app n0 lf-mk-app swap lf-mk-app ;
: cast ( a c-addr u -- e ) n0 lf-mk-eq-refl -rot rec6 ;
: add2 ( a b -- e ) s" Nat.add" lf-mk-const0 rot lf-mk-app swap lf-mk-app ;
: uncast2 ( e -- a b ) lf-simp-remove-casts lf-meta-args2 ;
T{ h0 s" Eq.rec" cast n0 add2 uncast2 n0 h0 s" Eq.ndrec" cast add2 uncast2 -> h0 n0 n0 h0 }T
T{ h0 s" Eq.rec" cast s" Eq.ndrec" cast n0 add2 uncast2 -> h0 n0 }T
n0 h0 s" Eq.rec" rec6 constant rec-h
T{ rec-h s" Eq.rec" cast n0 add2 uncast2 -> rec-h n0 }T
: kept? ( e -- flag ) dup lf-simp-remove-casts = ;
T{ rec-h n0 add2 kept? h0 s" Eq.rec" cast n0 lf-mk-app n0 add2 kept? -> true true }T
T{ h0 n0 lf-mk-eq-refl s" Eq.mpr" rec6 n0 add2 kept? n0 kept? -> true true }T
bye
