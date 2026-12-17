\ Simp's theorem set for simp only (plan row FE9, simp slice SL1a-1 of
\ docs/design/TACTIC_SIMP.md): Lean 4.35.0's SimpTheorems as
\ elabSimpArgs fills it (src/lean/Lean/Meta/Tactic/Simp/SimpTheorems.lean;
\ Elab/Tactic/Simp.lean:268-300, 512). A theorem is a record of the
\ context slab simp-thms; its number is the value the set's two trees
\ (pre and post, discr-tree.fs) hold under its keys.
\ - lf-simp-set-new ( -- ): an empty set. The trees' keys are elab-keys
\   (elab-keys.fs) of the key scope its caller opened (discr-keys.fs's
\   lf-dt-scoped around the whole simp call), so they live as long as the
\   set is used.
\ - lf-simp-add-decl-as ( d post o -- ): mkSimpTheoremCore (502) of the
\   constant d (an equation, or a helper theorem simp/preprocess.fs's
\   lf-simp-add-const made), at the default priority 1000, origin o: d's
\   type under simpGlobalConfig (meta-config.fs's lf-with-simp-keys), one
\   metavariable depth deeper, through forallMetaTelescopeReducing (its
\   level parameters fresh level metavariables), must be an Eq; its left
\   side's full keys (mkPath, noIndexAtArgs false, 470); its rfl flag
\   Lean's defeq tag (aux-lemma.fs's lf-defeq-tag?: a helper's own, else
\   simp-data.fs's simp-defeq?); its perm flag isPerm (291, below) of
\   its sides, after the keys as Lean does: rewrite.fs rewrites with a
\   perm theorem only to a smaller term (acLt, Rewrite.lean:141,
\   ac-lt.fs). A rule of a lemma the default set holds takes
\   its record's keys when they are wider (Lean's no_index), so it
\   replaces the value in place. lf-simp-add-decl ( d post -- ): the
\   same with origin .decl d post false. lf-simp-thm-of ( d -- t ): a
\   record of declaration d in no tree (origin .decl d, rfl its defeq
\   tag), the theorem tryTheorem? is given directly (Meta.unfold's pre,
\   simpMatchCore).
\ - lf-simp-add-named ( c-addr u -- ): SimpTheorems.addConst (post, not
\   inverted) of the constant of that name: lf-simp-add-decl of it
\   (simp only's builtins, args.fs; split's set, meta-tactic/split.fs).
\ - lf-simp-add-hyp-as ( h post o -- ): mkSimpTheoremCore of the proof
\   h, a hypothesis or the term preprocess made of one (the caller's:
\   simp/preprocess.fs), origin o (.stx, Elab/Tactic/Simp.lean:363, or
\   .fvar for '*): its type, through forallMetaTelescopeReducing and
\   whnf'd under mkIndexConfig (lf-with-simp-index), must be an Eq;
\   head-only keys (lf-dt-path-head, noIndexAtArgs true, 509); rfl false
\   (isRflProof of a term that is no constant); its perm flag as above
\   (h : True is True = True, a perm theorem). lf-simp-add-hyp ( h post
\   -- ): the same with a new .stx origin.
\ - Origins (SimpTheorems.lean:73-118, 599-690; one cell, encoded by
\   simp-set-data.fs's lf-simp-origin): lf-simp-decl-origin ( d inv --
\   o ), lf-simp-stx-origin ( -- o ) (a new one each call),
\   lf-simp-other-origin ( -- o ) (.other, a new one each call: mkFreshId,
\   SimpAll.lean:101, numbered with the .stx ones as Lean's fresh ids are),
\   lf-simp-fvar-origin ( fvar -- o ); a theorem added erases its
\   origin's converse where that is a lemma (eraseFwdIfBwd) and puts its
\   origin in lemmaNames;
\   lf-simp-lemma? ( o -- flag ) isLemma; lf-simp-erased? ( o -- flag );
\   lf-simp-fvar-erased? ( fvar -- flag ) isErased (.fvar fvar) ('* and
\   simp_all's initEntries);
\   lf-simp-erase-core ( o -- ) eraseCore (erased, out of lemmaNames, a
\   declaration's name out of toUnfold); lf-simp-erase ( o -- ) erase (a
\   lemma or a name to unfold, else its converse where that is a lemma,
\   else nothing: Lean's warning, which LeanForth does not print);
\   lf-simp-unerase ( o -- ); lf-simp-without ( i*x o xt -- j*x ),
\   eraseTheorem (Main.lean:886): xt run with o erased, its flags put
\   back after; lf-simp-thm-erased? ( t -- flag ), the rewrite's
\   inErasedSet test (Rewrite.lean:283).
\ A theorem whose proof is in the set already takes its record again
\   (insertVal's BEq SimpTheorem compares proofs, Basic.lean:139).
\ - lf-simp-pre lf-simp-post ( -- tree ); lf-simp-thms# ( -- n );
\   lf-simp-thm-proof ( t -- x ) (the declaration, or the free variable),
\   lf-simp-thm-decl? lf-simp-thm-post? lf-simp-thm-rfl? lf-simp-thm-perm?
\   ( t -- flag ), lf-simp-thm-prio ( t -- n ).
\ The default set (simp/default-set.fs, simp group 4): lf-simp-set-data!
\ ( pre-kind post-kind -- ) makes the trees ranked-record indexes
\ (data-index.fs) of format 4.1's lemmas, each root built at its first
\ query; lf-simp-default? ( -- flag ); lf-simp-data-entry ( v -- t
\ outcome ), the record of a lemma value of the data (a left-out one with
\ no proof, its rfl flag true); lf-simp-thm-usable ( t -- ), run before a
\ theorem is tried: a left-out lemma unsupported, a data lemma's keys
\ recomputed once (sth-decl-keys) and compared with its record's
\ (elab-keys-compare: the same, or wider, Lean's no_index, the record's
\ used; a difference unsupported), its perm flag isPerm of the statement,
\ which must be the record's (a difference unsupported);
\ lf-simp-unfold? ( d -- flag ), isDeclToUnfold (662) of a
\ declaration: one simp [f] put in toUnfold (lf-simp-add-unfold ( d -- ),
\ addDeclToUnfoldCore 654, un-erasing it) or a simp_unfold record of the
\ default set's data, and not erased since (eraseCore of its .decl origin
\ takes it out). lf-simp-with-prio ( i*x n xt -- j*x ): xt run with the
\ rules it adds at priority n (mkSimpTheoremFromConst's prio, 465), the
\ default 1000 back after. A rule added to the default set (lf-simp-add-decl,
\ lf-simp-add-hyp) forces its root first (lf-rix-force), so it goes in
\ after the root's values and a lemma the set holds keeps its record.
\ Throws as meta-must.fs's words do. Untrusted: a theorem only proposes
\ a rewrite whose proof the kernel checks. State: the slab simp-thms, the
\ two tree records, the record sts (the set is the default one) and the
\ memo simp-origins, emptied by lf-simp-set-new and given back by the
\ teardown.
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../lib/slab.fs
require ../../lib/context.fs
require ../../lib/memo.fs
require ../../lib/bounds.fs
require ../discr-tree.fs
require ../aux-lemma.fs
require ../data-index.fs
require ../simp-data.fs
require ../simp-set-data.fs
require ../../core/annotations.fs
require ../../core/let-terms.fs
require ../../core/projections.fs
require ../../present/print-analysis.fs
require ../term-eqv.fs
require ../app-builder.fs
require ./types.fs

begin-structure /sth
  field: sth-proof   \ the declaration, or the hypothesis's free variable
  field: sth-decl?   \ true: sth-proof is a declaration (origin .decl)
  field: sth-post   field: sth-prio   field: sth-rfl
  field: sth-data    \ the default set's lemma record + 1, -1 a left-out one, 0 none
  field: sth-checked \ true: the lemma's keys recomputed and found its record's
  field: sth-origin  \ its origin (below)
  field: sth-perm    \ true: isPerm of its sides (a rule's; a data lemma's is sth-check's)
end-structure
/sth context-slab: simp-thms
/rix context-record: simp-pre-tree    \ data-index.fs's: a plain tree, or the
/rix context-record: simp-post-tree   \ default set's (lf-simp-set-data!)
begin-structure /sts
  field: sts-default
  field: sts-stx      \ the last .stx origin's number
  field: sts-prio     \ the priority of the rules added now + 1; 0 the default
end-structure
/sts context-record: sts
\ Origins (SimpTheorems.lean:73-118): simp-set-data.fs's one cell, its
\ key and kind: .decl d _ inv (d's data declaration, so-k-data, or a text
\ declaration d, so-k-text; inv its bit), .fvar h (h, so-k-fvar), .stx (a
\ number of its own, so-k-stx); a left-out lemma's (so-k-none: its origin
\ not kept, never equal to another); a declaration's name in the set's
\ toUnfold (its data declaration, so-k-unfold).
\ The set's lemmaNames, erased and toUnfold (599-610) as flags of the
\ origins named so far: simp-origins, a memo (lib/memo.fs) from an
\ origin to its flags, none for an origin not in it; the default set's
\ lemmaNames are its data's (simp-set-data.fs's simp-lemma-of?) unless
\ an entry says.
1 constant so-erased   2 constant so-in   4 constant so-out
/memo context-record: simp-origins
: sth-trees-free ( -- ) simp-pre-tree lf-rix-free simp-post-tree lf-rix-free ;
' sth-trees-free context-teardown
:noname ( -- ) simp-origins memo-free ; context-teardown
1000 constant lf-simp-default-prio
: lf-simp-set-new ( -- )
  simp-thms slab-clear sth-trees-free 0 simp-pre-tree lf-rix-kind!
  0 simp-post-tree lf-rix-kind! sts /sts erase simp-origins memo-clear ;
: lf-simp-set-data! ( pre-kind post-kind -- )
  simp-post-tree lf-rix-kind! simp-pre-tree lf-rix-kind! true sts sts-default ! ;
: lf-simp-default? ( -- flag ) sts sts-default @ ;
: lf-simp-post-tree ( -- tree ) simp-post-tree ;   \ as it is, its roots not made
: sth-rooted ( tree -- tree ) dup lf-rix-roots lf-must ;
: lf-simp-pre ( -- tree ) simp-pre-tree sth-rooted ;
: lf-simp-post ( -- tree ) simp-post-tree sth-rooted ;
: lf-simp-thms# ( -- n ) simp-thms slab-count ;
: sth ( t -- addr ) simp-thms slab-at ;
: lf-simp-thm-proof ( t -- x ) sth sth-proof @ ;
: lf-simp-thm-decl? ( t -- flag ) sth sth-decl? @ ;
: lf-simp-thm-post? ( t -- flag ) sth sth-post @ ;
: lf-simp-thm-prio ( t -- n ) sth sth-prio @ ;
: lf-simp-thm-perm? ( t -- flag ) sth sth-perm @ ;
: lf-simp-thm-rfl? ( t -- flag ) sth sth-rfl @ ;

\ ---- The origins named so far: an origin's flags, 0 for one not named;
\ the memo made at its first write (a key of one cell, a value of one).
: so-flags@ ( o -- flags ) 0 simp-origins memo@ 0= if 0 then ;
: so-live ( -- ) simp-origins memo-live? 0= if 1 1 simp-origins memo-init lf-must then ;
: so-flags! ( flags o -- ) so-live 0 simp-origins memo! lf-must ;
: so-set ( o bits -- ) over so-flags@ or swap so-flags! ;
: so-clear ( o bits -- ) invert over so-flags@ and swap so-flags! ;
: lf-simp-erased? ( o -- flag ) so-flags@ so-erased and 0<> ;
\ Origin keys: a declaration's (its data declaration, else d itself), a
\ hypothesis's or term's (mkFreshId, Elab/Tactic/Simp.lean:362, 369).
: so-decl-key ( d -- key kind )
  dup lf-menv-elab if nip so-k-data else so-k-text then ;
: lf-simp-decl-origin ( d inv -- o ) >r so-decl-key r> lf-simp-origin ;
: so-fresh ( kind -- o ) 1 sts sts-stx +! sts sts-stx @ swap false lf-simp-origin ;
: lf-simp-stx-origin ( -- o ) so-k-stx so-fresh ;
: lf-simp-other-origin ( -- o ) so-k-other so-fresh ;
: lf-simp-fvar-origin ( fvar -- o ) so-k-fvar false lf-simp-origin ;
: lf-simp-fvar-erased? ( fvar -- flag ) lf-simp-fvar-origin lf-simp-erased? ;
\ toUnfold (isDeclToUnfold, 662): the names simp [f] put in
\ (addDeclToUnfoldCore, 654: so-in on the name's own origin, keyed as a
\ .decl origin is) and the default set's simp_unfold records, less the
\ names erased (eraseCore, 615).
: so-unfold ( key -- o ) so-k-unfold false lf-simp-origin ;
: so-decl-kind? ( o -- flag ) so-kind dup so-k-data = swap so-k-text = or ;
: so-unfold-of ( o -- o' ) so-key so-unfold ;
: so-unfold-data? ( o -- flag )
  dup so-kind so-k-data = lf-simp-default? and 0= if drop false exit then
  so-key simp-unfold? ;
: so-unfolds? ( o -- flag )   \ o a .decl origin
  dup so-unfold-of so-flags@ dup so-erased and if 2drop false exit then
  so-in and if drop true else so-unfold-data? then ;
: lf-simp-unfold? ( d -- flag ) false lf-simp-decl-origin so-unfolds? ;
: lf-simp-add-unfold ( d -- )
  false lf-simp-decl-origin so-unfold-of dup so-erased so-clear so-in so-set ;
\ isLemma (668): an entry's word, else the default set's data.
: so-data? ( o -- flag )
  dup so-kind so-k-data = lf-simp-default? and if simp-lemma-of? else drop false then ;
: lf-simp-lemma? ( o -- flag )
  dup so-flags@ dup so-in and if 2drop true exit then so-out and if drop false exit then
  so-data? ;
\ eraseCore (612): erased, out of lemmaNames, a declaration's name out of
\ toUnfold (toUnfoldThms are not in the data: none to erase).
: lf-simp-erase-core ( o -- )
  dup so-in so-clear dup so-erased so-out or so-set
  dup so-decl-kind? if so-unfold-of dup so-in so-clear so-erased so-set else drop then ;
: lf-simp-unerase ( o -- ) so-erased so-clear ;   \ unerase (640)
\ eraseTheorem (Main.lean:886): xt run with o erased (eraseCore), o's
\ flags put back after, as Lean erases it in a copy of the context. A
\ throw ends the simp call, whose set the tactic then makes anew.
: lf-simp-without ( i*x o xt -- j*x )
  over dup so-flags@ 2>r swap lf-simp-erase-core execute 2r> swap so-flags! ;
: lf-simp-thm-erased? ( t -- flag )   \ inErasedSet (Rewrite.lean:283)
  simp-origins memo-count if sth sth-origin @ lf-simp-erased? else drop false then ;
\ erase (675) of a declaration's origin: eraseCore when it is a lemma or
\ the name one to unfold; else its converse's when that is a lemma; else
\ Lean's warning "does not have the [simp] attribute" (689), which
\ changes nothing (LeanForth prints no warning).
: so-unfold-name? ( o -- flag ) dup so-decl-kind? if so-unfolds? else drop false then ;
\ The converse of a declaration's origin erased where it is a lemma
\ (erase's second case; addSimpTheorem's eraseFwdIfBwd, 634).
: so-erased-if-lemma ( o -- ) dup lf-simp-lemma? if lf-simp-erase-core else drop then ;
: so-converse-erased ( o -- )
  dup so-decl? if so-converse so-erased-if-lemma else drop then ;
: lf-simp-erase ( o -- )
  dup lf-simp-lemma? over so-unfold-name? or
  if lf-simp-erase-core else so-converse-erased then ;
\ addSimpTheorem's (643): eraseFwdIfBwd, then lemmaNames; the origin
\ kept on theorem t's record (review simp-family-1-d M5).
: sth-origin! ( o -- o ) dup so-converse-erased dup so-out so-clear dup so-in so-set ;
: sth-origin-of ( t o -- t ) sth-origin! over sth sth-origin ! ;

\ ---- The record: found by its proof, else claimed.
: sth-same? ( proof decl? t -- flag ) sth dup sth-proof @ swap sth-decl? @ d= ;
: sth-find ( proof decl? -- t true | false )
  lf-simp-thms# 0 ?do 2dup i sth-same? if 2drop i true unloop exit then loop 2drop false ;
: sth-new ( proof decl? -- t )
  1 simp-thms slab-claim lf-must dup >r sth dup /sth erase
  tuck sth-decl? ! sth-proof ! r> ;
: sth-claim ( proof decl? -- t ) 2dup sth-find 0= if sth-new exit then nip nip ;
: sth-prio-now ( -- n ) sts sts-prio @ 1- dup 0< if drop lf-simp-default-prio then ;
: lf-simp-with-prio ( i*x n xt -- j*x ) swap 1+ sts sts-prio cell-with ;
: sth-flags! ( post rfl t -- t )
  dup >r sth tuck sth-rfl ! tuck sth-post ! sth-prio-now swap sth-prio ! r> ;
: sth-tree ( post -- tree ) if simp-post-tree else simp-pre-tree then ;
\ Lean adds a rule to a set whose trees hold every lemma already
\ (Elab/Tactic/Simp.lean:434): the default set's root of the rule's
\ first key is built before the rule goes in after its values.
: sth-root-ready ( k t -- k t ) 2dup lf-simp-thm-post? sth-tree lf-rix-force lf-must ;
: sth-insert ( t k n -- )
  rot >r over r> sth-root-ready nip
  dup lf-simp-thm-post? sth-tree lf-dtree-insert lf-must ;

\ ---- The keys (mkSimpTheoremKeys, 380): the left side of an Eq.
\ isPerm (291-303), clause by clause: two applications by their
\ functions, then their arguments; an annotation (Lean's mdata) taken off
\ either side; two metavariables by isDefEq; two lambdas or two pis by
\ their domains, then their bodies; two lets by their types, values,
\ then bodies; two projections by their index, then their structures;
\ anything else by Lean's == (term-eqv.fs). Lean opens two binders'
\ bodies with one new local (withLocalDeclD, instantiate1); no clause
\ reads the context and the local occurs nowhere else, so the bodies
\ compared with their bound variable in place give Lean's answer.
defer sth-perm? ( s t -- flag )
\ With flag, isPerm of the second parts (an application's argument, a
\ binder's body, a projection's structure); else false.
: sth-and-seconds ( s t flag -- flag )
  if lf-terms-second@ sth-perm? else 2drop false then ;
: sth-parts ( s t -- flag ) 2dup lf-pp-firsts sth-perm? sth-and-seconds ;
: sth-let-types ( s t -- flag ) lf-let-type swap lf-let-type swap sth-perm? ;
\ A let: type, value, then the binder lambda (type again, and body). The
\ second comparison of the types gives the first's answer again (isPerm
\ assigns only on the first, and the same pair then unifies at once), so
\ the answer is Lean's type, value, body order (review simp-b4 L2).
: sth-let ( s t -- flag )
  2dup sth-let-types 0= if 2drop false exit then
  2dup lf-pp-firsts sth-perm? -rot lf-terms-second@ rot sth-and-seconds ;
: sth-indices= ( s t -- flag ) lf-pp-firsts lf-proj-idx swap lf-proj-idx = ;
: sth-proj ( s t -- flag ) 2dup sth-indices= sth-and-seconds ;
\ The clause of two terms: their tag when both have it (a let of either
\ kind lf-tag-let), else 0 (==).
: sth-tag ( e -- tag ) lf-term-tag@ dup lf-tag-let-nondep = if drop lf-tag-let then ;
: sth-pair-tag ( s t -- s t tag ) 2dup sth-tag swap sth-tag over = and ;
: sth-clause ( s t tag -- flag ) case
    lf-tag-app of sth-parts endof   lf-tag-lam of sth-parts endof
    lf-tag-pi of sth-parts endof   lf-tag-let of sth-let endof
    lf-tag-projection of sth-proj endof   lf-tag-mvar of lf-defeq! endof
    >r lf-eqv! r> endcase ;
:noname ( s t -- flag ) lf-annot-strip swap lf-annot-strip swap sth-pair-tag sth-clause ;
is sth-perm?
\ mkSimpTheoremCore (502-511): the left side's keys, then isPerm.
: sth-keyed-sides ( lhs rhs k n -- k n perm ) 2swap sth-perm? ;
: sth-decl-path ( d -- k n perm )
  lf-const-meta-applied nip lf-simp-sides over lf-dt-path lf-must sth-keyed-sides ;
: sth-decl-keyed ( d -- k n perm ) ['] sth-decl-path lf-with-simp-keys ;
: sth-decl-keys ( d -- k n perm ) ['] sth-decl-keyed lf-with-new-depth ;
\ Its root built first, so that a lemma the default set holds already
\ keeps its record (insertVal's equality by proof: replaced in place).
: sth-forced ( k post -- ) sth-tree lf-rix-force lf-must ;
: sth-decl-flags ( d post -- t ) over lf-defeq-tag? rot true sth-claim sth-flags! ;
: sth-perm! ( t k n perm -- t k n ) 2over drop sth sth-perm ! ;
\ d's keys, then the root of the first built before d's record is claimed
\ (sth-claim then finds a record of the default set's, which keeps it; a
\ claim first would make a second record: fault bracket-before-root).
: sth-keys-rooted ( d post -- d post k n perm )
  over sth-decl-keys 2over swap sth-forced ;
: sth-decl-record ( o d post k -- t k ) >r sth-decl-flags swap sth-origin-of r> ;
\ A rule of a lemma the default set holds (the record sth-claim found):
\ its record's keys when they are wider than those recomputed (Lean's
\ no_index, an mdata node the export drops: Lean made both from the
\ annotated statement), so the rule replaces the value in place; else
\ those recomputed.
: sth-record ( t -- i ) sth sth-data @ 1- ;
: sth-recorded ( t -- k n ) sth-record simp-lemma-keys ;
: sth-wider? ( k n t -- flag ) sth-recorded 2swap elab-keys-compare elab-keys-wider = ;
: sth-keys-for ( k n t -- k' n' )
  dup sth sth-data @ 0> 0= if drop exit then
  >r 2dup r@ sth-wider? if 2drop r> sth-recorded else r> drop then ;
: sth-rule-keys ( t k n -- t k' n' ) 2>r dup 2r> rot sth-keys-for ;
: lf-simp-add-decl-as ( d post o -- )
  -rot sth-keys-rooted 2>r sth-decl-record 2r> sth-perm! sth-rule-keys sth-insert ;
: lf-simp-add-decl ( d post -- ) over false lf-simp-decl-origin lf-simp-add-decl-as ;
: lf-simp-add-named ( c-addr u -- )
  lfa-intern lf-menv-find lf-must true lf-simp-add-decl ;
: lf-simp-thm-of ( d -- t )
  dup false lf-simp-decl-origin swap false sth-decl-flags tuck sth sth-origin ! ;
: sth-body ( type -- body ) 0 swap -1 ['] 2drop lf-forall-meta-telescope-reducing nip ;
: sth-hyp-path ( h -- k n perm )
  lf-infer! lf-instantiate! sth-body lf-whnf-r! lf-simp-sides
  over lf-dt-path-head lf-must sth-keyed-sides ;
: sth-hyp-keyed ( h -- k n perm ) ['] sth-hyp-path lf-with-simp-index ;
: lf-simp-add-hyp-as ( h post o -- )
  -rot over false sth-claim false swap sth-flags! rot sth-origin-of swap
  ['] sth-hyp-keyed lf-with-new-depth sth-perm! sth-insert ;
: lf-simp-add-hyp ( h post -- ) lf-simp-stx-origin lf-simp-add-hyp-as ;

\ ---- The default set's lemmas (simp/default-set.fs's trees): a record
\ per value of the data, made when its root is built.
\ A data lemma whose proof the library cannot decode (a string literal,
\ plan S5: unsupported) is kept as one the library lacks: its record is
\ made, and unsupported when the rewrite reaches it in candidate order.
: sth-undecoded ( x outcome -- x' outcome' )
  dup outcome-unsupported = if 2drop -1 outcome-ok then ;
: sth-v-proof ( v -- x outcome )
  dup 0< if drop -1 outcome-ok else simp-lemma-proof lf-menv-of-data sth-undecoded then ;
: sth-v-rfl ( v -- flag ) dup 0< if drop true else simp-lemma-rfl? then ;
: sth-v-data ( v -- x ) dup 0< if drop -1 else 1+ then ;
: sth-v-origin ( v -- o )
  dup 0< if drop 0 so-k-none false lf-simp-origin else simp-lemma-o then ;
: sth-put ( v addr xt off -- v addr ) >r >r over r> execute over r> + ! ;
: sth-fill ( v addr -- )
  dup /sth erase true over sth-decl? !  ['] sth-v-rfl 0 sth-rfl sth-put
  ['] simp-lemma-post? 0 sth-post sth-put  ['] simp-lemma-prio 0 sth-prio sth-put
  ['] sth-v-data 0 sth-data sth-put  ['] sth-v-origin 0 sth-origin sth-put 2drop ;
: sth-proof! ( x addr -- ) over 0< if -1 over sth-data ! then sth-proof ! ;
: lf-simp-data-entry ( v -- t outcome )
  dup sth-v-proof ok-then? 0= if nip no-result exit then
  1 simp-thms slab-claim ok-then? 0= if nip nip no-result exit then
  >r swap r@ sth sth-fill r@ sth sth-proof! r> outcome-ok ;
\ Before a lemma is tried: one the library lacks unsupported (its
\ statement is unknown); a data lemma's keys recomputed from its proof's
\ statement once, against its record's (elab-keys.fs's
\ elab-keys-compare): the same, or wider, a recorded star where the
\ statement gives a term (Lean's no_index, an mdata node the export
\ drops; SIMP_DATA.md §4, the wide rule), the record's keys used, as the
\ tree holds them; a difference unsupported. Its perm flag isPerm of the
\ statement, which must be the record's (Lean's: a difference
\ unsupported), kept for the rewrite's acLt test (rewrite.fs).
: sth-perm-same ( t perm -- )
  over sth-record simp-lemma-perm? 0<> over 0<> <> if lf-unported then
  swap sth sth-perm ! ;
: sth-keys-usable ( t -- )
  dup dup sth-recorded rot lf-simp-thm-proof sth-decl-keys >r elab-keys-compare
  elab-keys-differ = if lf-unported then r> sth-perm-same ;
: sth-check ( t -- ) dup sth-keys-usable true swap sth sth-checked ! ;
: lf-simp-thm-usable ( t -- )
  dup sth sth-data @ dup 0< if lf-unported then
  0= over sth sth-checked @ or if drop exit then sth-check ;

base !   \ the BASE this file was loaded with
