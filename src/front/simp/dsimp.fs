\ dsimp, simp's definitional simplifier (plan row 9.4.8z19, simp family
\ slice 4): Lean 4.35.0's dsimpImpl (src/lean/Lean/Meta/Tactic/Simp/
\ Main.lean:469-529) with the default methods' dpre and dpost
\ (dpreDefault, dpostDefault, Rewrite.lean:401-419; mkMethods 652), on
\ front/transform.fs's lf-meta-transform (Meta.transformWithCache with
\ skipInstances, Simp.Config.instances false).
\ - lf-dsimp ( e -- e' ): dsimp of e with simp/theorems.fs's set, inside
\   a simp run or the dsimp of a goal (simp/goal.fs's lf-goal-dsimp),
\   whose context it uses. pre: an rfl theorem of the set's pre tree that
\   rewrites e (drewritePre, simp/rewrite.fs's lf-simp-rewrite? with
\   rfl-only: visit its result), else the set's pre dsimprocs (simp/
\   main.fs's hook lf-simp-dprocs: their step), then on what that leaves
\   (continue) doNotVisitOfNat, doNotVisitOfScientific and
\   doNotVisitCharLit (486-513: a literal whose head the set does not
\   unfold given to dpost, its continue made done) and doNotVisitProofs
\   (476: a proof done, backward.dsimp.proofs off), else continue. post:
\   dpost (the post tree's rfl theorems, the post dsimprocs), then on
\   continue dsimpReduce (469): reduce (main.fs's lf-simp-reduce), a
\   free variable then reduceFVar (main.fs's sm-fvar: a let variable not
\   supported yet, zetaDelta off), the result visited when it is not e
\   (==), else done. A theorem that needs its hypothesis discharged is
\   unsupported outside a simp walk (simp/discharge.fs).
\ - lf-dsimp-main ( e -- e' ): dsimpMain (753-760, Meta.dsimp 776): lf-dsimp
\   under withSimpContext (main.fs's lf-with-simp-context), rewrite.fs's
\   frames forgotten after a throw; the mode a simp run left (Meta.unfold's,
\   split's neutralConfig and discharger) cleared first (main.fs's
\   lf-simp-mode-off), so the dsimp is the default methods' and config's
\   whatever ran before, a thrown run included.
\ simp/main.fs's hook lf-simp-dsimp is lf-dsimp (simp/goal.fs loads this
\ file), so simp's dsimp of a dependent argument, of a binder's domain
\ and of a pi that is no proposition is this one.
\ Not ported: a dsimproc's continue with a new term (unsupported; no
\ builtin dsimproc of Lean 4.35.0 gives one), the dsimp cache kept across a run's calls
\ (withInDSimpWithCache: the results are the same, each call caches its
\ own), Simp.Config's instances and dsimp options (no config syntax).
\ Throws as meta-must.fs's words do. Untrusted: the kernel checks every
\ finished term. State: none of its own (transform.fs's and rewrite.fs's).
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../../lib/lib.fs
require ../../core/terms.fs
require ../../core/annotations.fs
require ../transform.fs
require ./types.fs
require ./theorems.fs
require ./rewrite.fs
require ./main.fs

\ The DStep of main.fs's hook and transform.fs's TransformStep share
\ simp/types.fs's numbers.
lf-simp-done lf-tf-done <> lf-simp-visit lf-tf-visit <> or
lf-simp-continue lf-tf-continue <> or
  [if] .( dsimp: simp's and transform's step numbers differ) abort [then]

\ ---- dpre and dpost: an rfl theorem of the phase's tree (visit), else
\ the phase's dsimprocs. A dsimproc's continue with a new term is not
\ supported (dandThen hands it on, and transform keeps it only when no
\ later step continues with none); no builtin dsimproc gives one, so a
\ continue below is always Lean's continue none.
: dsp-rewrite? ( e tree -- e' true | e false )
  over swap true lf-simp-rewrite? if drop nip true else false then ;
: dsp-tree ( post? -- tree ) if lf-simp-post else lf-simp-pre then ;
: dsp-check ( e e' step -- e' step )
  dup lf-tf-continue <> if rot drop exit then
  drop tuck <> if lf-unported then lf-tf-continue ;
: dsp-procs ( e post? -- e' step ) over swap lf-simp-dprocs dsp-check ;
: dsp-d ( e post? -- e' step )
  tuck dsp-tree dsp-rewrite? if nip lf-tf-visit else swap dsp-procs then ;

\ ---- doNotVisitOfNat and its two siblings: a literal whose head the set
\ unfolds visited, else dpost's step, its continue done.
: dsp-literal ( e -- e' step )
  dup lf-meta-head sm-unfold? if lf-tf-continue exit then
  true dsp-d dup lf-tf-continue = if drop lf-tf-done then ;
: dsp-not-visited ( e -- e' step )
  dup sm-literal? if dsp-literal exit then
  dup lf-is-proof! if lf-tf-done else lf-tf-continue then ;
\ An annotation (mdata) node is not supported yet: the dsimprocs' ports
\ read their operands without consumeMData (simp/simprocs/nat.fs).
: dsp-pre ( e -- e' step )
  dup lf-annot? if lf-unported then
  false dsp-d dup lf-tf-continue = if drop dsp-not-visited then ;

\ ---- dsimpReduce, after dpost.
: dsp-reduce ( e -- e' step )
  dup lf-simp-reduce dup lf-meta-fvar? if sm-fvar then
  2dup lf-eqv! if drop lf-tf-done else nip lf-tf-visit then ;
: dsp-post ( e -- e' step )
  true dsp-d dup lf-tf-continue = if drop dsp-reduce then ;

: lf-dsimp ( e -- e' ) ['] dsp-pre ['] dsp-post lf-meta-transform ;
' lf-dsimp is lf-simp-dsimp
: dsp-guarded ( e -- e' ) ['] lf-dsimp catch ?dup if lf-simp-rewrite-reset throw then ;
: lf-dsimp-main ( e -- e' ) lf-simp-mode-off ['] dsp-guarded lf-with-simp-context ;

base !   \ the BASE this file was loaded with
