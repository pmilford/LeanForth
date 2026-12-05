\ Unit tests of src/front/transform.fs (simp family slice 2, plan row
\ 9.4.8z19): Lean's Core.transform (lf-transform) and zetaDeltaFVars of
\ one variable (lf-zeta-delta-fvar), and instantiate.fs's
\ lf-meta-beta-rev (Expr.betaRev), by the classes of docs/development/
\ TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: each step of pre and post (done, visit, continue with a new
\    node), each node kind's parts (application, binder, let, projection,
\    annotation, leaf), the cache (a shared node met once), the node kept
\    when no part changed; betaRev's cases;
\ 3. stack effects: each T{ }T checks the depth;
\ 5. resources: the depth limit (unsupported), a run nested in a hook
\    (unsupported), heap and room sweeps (full, never another answer);
\ 6. state: a hook's throw passes through and the next run works.
\ delta.fs's use (Core.transform's revisit) is tested in tests/front/
\ tactics/batch-a/test.fs. Nothing here checks or accepts a theorem.
include ../support/tester.fs
include ../support/heap-watch.fs
include ../support/meta-sweeps.fs
require ../../src/load/front.fs
require ../../src/front/transform.fs
decimal

lf-author-begin lf-mctx-reset lf-lctx-reset 100000 lf-term-capacity! drop
: app ( f a -- t ) lf-term-app 0= abort" app" ;
: lam ( type body -- t ) lf-term-lam 0= abort" lam" ;
: fa ( type body -- t ) lf-term-pi 0= abort" pi" ;
: bv ( i -- t ) lf-term-bvar 0= abort" bvar" ;
: fvar ( type -- fvar ) lf-lctx-local ok? 0= abort" fvar" ;
: ann ( t -- t' ) lf-annot-match lf-annot ok? 0= abort" annotation" ;
: eqv? ( a b -- flag ) lf-meta-eqv drop ;
lf-meta-throw-base outcome-unsupported - constant thrown-unsupported
0 lf-term-sort drop constant prop
prop fvar constant x   prop fvar constant y   prop fvar constant z
prop fvar constant w   prop fvar constant f   prop fvar constant gv

\ ---- The hooks: x becomes y (done), counting pre's calls; x visits y and
\ y becomes z; post makes z w (visit), or x (visit, then x's pre).
variable pres
: rep-pre ( e -- e' step )
  1 pres +! dup x = if drop y lf-tf-done else lf-tf-continue then ;
: vis-pre ( e -- e' step )
  dup x = if drop y lf-tf-visit exit then
  dup y = if drop z lf-tf-done else lf-tf-continue then ;
: zw-post ( e -- e' step ) dup z = if drop w lf-tf-visit else lf-tf-done then ;
: zx-post ( e -- e' step ) dup z = if drop x lf-tf-visit else lf-tf-done then ;
: none ( e -- e' ) ['] lf-tf-pre-none ['] lf-tf-post-none lf-transform ;
: rep ( e -- e' ) 0 pres ! ['] rep-pre ['] lf-tf-post-none lf-transform ;

\ ---- Every kind of node: the default steps give the node itself (with
\ sharing off, a rebuilt node would be another); x replaced everywhere.
f x app prop gv x app lam app constant t1
: let-x ( -- t ) x prop x lam false lf-let-make 0= abort" let" ;
: proj-x ( -- t ) x s" Prod" lfa-intern 0 lf-proj-of ok? 0= abort" proj" ;
lf-term-sharing? constant sharing-was   false lf-term-sharing!
T{ t1 none t1 = let-x dup none = x ann dup none = proj-x dup none = -> true true true true }T
T{ prop x fa dup none = x none -> true x }T
sharing-was lf-term-sharing!
T{ t1 rep f y app prop gv y app lam app eqv? -> true }T
T{ let-x rep y prop y lam false lf-let-make drop eqv? -> true }T
T{ x ann rep dup lf-annot? swap lf-annot-child -> true y }T
T{ proj-x rep lf-term-second@ -> y }T
T{ prop x fa rep prop y fa eqv? z rep -> true z }T
\ withApp: f a1 a2 has the parts f, a1 and a2; a shared node is met once
\ (the cache): pre sees the application, f and x.
T{ f x app x app rep pres @ swap f y app y app eqv? -> 3 true }T
T{ t1 rep drop pres @ -> 7 }T

\ ---- pre's visit: its term visited, then post on that term's image (z,
\ which y's done gave without post, made w); post's visit: its term
\ visited; continue with a new node: that node's parts.
T{ f x app ' vis-pre ' lf-tf-post-none lf-transform f z app eqv? -> true }T
T{ f x app ' vis-pre ' zw-post lf-transform f w app eqv? -> true }T
T{ f z app ' lf-tf-pre-none ' zw-post lf-transform f w app eqv? -> true }T
T{ f z app ' rep-pre ' zx-post lf-transform f y app eqv? -> true }T
: gx-pre ( e -- e' step )
  dup f = if drop gv x app lf-tf-continue exit then
  dup x = if drop y lf-tf-done else lf-tf-continue then ;
T{ f ' gx-pre ' lf-tf-post-none lf-transform gv y app eqv? -> true }T

\ ---- Resources: a run in a hook, a term deeper than tf-depth-max, a
\ hook's throw; each time the next run works.
: nest-pre ( e -- e' step ) dup none drop lf-tf-continue ;
\ A run that throws: its code (the three inputs the catch put back dropped).
: t-code ( e pre post -- code ) ['] lf-transform catch nip nip nip ;
T{ t1 ' nest-pre ' lf-tf-post-none t-code -> thrown-unsupported }T
T{ t1 rep f y app prop gv y app lam app eqv? -> true }T
: deep ( n -- t ) x swap 0 ?do prop swap lam loop ;
T{ 300 deep rep 300 deep eqv? 300 deep rep lf-term-lam? -> false true }T
T{ 400 deep ' rep-pre ' lf-tf-post-none t-code -> thrown-unsupported }T
\ At most xf-depth-max visits in progress (review simp-family-2 L1): 383
\ binders and x below them are 384; 384 binders would be 385.
T{ 383 deep rep lf-term-lam? xf-frames frame-busy? -> true false }T
T{ 384 deep ' rep-pre ' lf-tf-post-none t-code xf-frames frame-busy?
   -> thrown-unsupported false }T
T{ 383 deep rep 383 deep eqv? -> false }T
: throw-pre ( e -- e' step ) dup z = if 77 throw then lf-tf-continue ;
T{ f z app ' throw-pre ' lf-tf-post-none t-code -> 77 }T
T{ f x app rep f y app eqv? -> true }T
\ The thrown run's activations and images are gone after the next run
\ (re-check R5): none pile up.
T{ f z app ' throw-pre ' lf-tf-post-none t-code f x app rep drop
   xf-acts slab-count xf-vals slab-count -> 77 0 0 }T

\ ---- Sweeps: the k-th allocation refused (the frames, the parts'
\ images and the cache given back first), room for j more terms: full or
\ the answer, never another.
: rep-pass ( e -- e' outcome ) ['] rep 1 1 lf-meta-catch ;
: xf-anew ( -- )
  xf-frames frame-free xf-acts sweep-slab-anew xf-vals sweep-slab-anew xf-cache memo-free ;
' xf-anew sweep-slabs-xt !
T{ t1 ' rep-pass heap-sweep swept? -> true }T
T{ 1 heap-refusals ! xf-anew t1 rep-pass t1 rep-pass nip -> -1 outcome-full outcome-ok }T
T{ t1 ' rep-pass room-sweep swept? -> true }T
' noop sweep-slabs-xt !

\ ---- zetaDeltaFVars: v := fun a => a applied, alone, under another
\ head; another let variable u kept; a value that is no lambda applied as
\ it is, its head annotation dropped (Expr.beta).
: let-var ( type value -- fvar ) lf-lctx-let ok? 0= abort" let variable" ;
prop prop fa  prop 0 bv lam  let-var constant v
prop prop fa  gv ann  let-var constant u
T{ v x app v lf-zeta-delta-fvar -> x }T
T{ v v lf-zeta-delta-fvar prop 0 bv lam eqv? -> true }T
T{ gv v x app app v lf-zeta-delta-fvar gv x app eqv? -> true }T
T{ u x app dup v lf-zeta-delta-fvar = -> true }T
T{ u x app u lf-zeta-delta-fvar gv x app eqv? u u lf-zeta-delta-fvar gv ann eqv? -> true true }T
T{ v v x app app v lf-zeta-delta-fvar -> x }T
\ A value holding an assigned metavariable: instantiated first, as
\ zetaDeltaFVars does (Transform.lean:229; review simp-family-2 M4).
: mvar ( type -- mvar ) mv-natural lf-mvar-new ok? 0= abort" mvar" ;
prop mvar constant mx
T{ mx x lf-mvar-assign -> outcome-ok }T
prop mx let-var constant vm
T{ vm vm lf-zeta-delta-fvar gv vm app vm lf-zeta-delta-fvar gv x app eqv? -> x true }T

\ ---- lf-meta-beta-rev: no arguments, f itself; a lambda's head beta;
\ an annotation at the head dropped; an application kept.
1 cells context-slab: t-args
: args ( t -- ) t-args lf-meta-spine 2drop ;
: beta ( f -- e ) t-args lf-meta-beta-rev ok? 0= abort" beta" ;
x args
T{ gv ann dup beta = -> true }T
f x app args
T{ prop 0 bv lam beta -> x }T
T{ prop 0 bv lam ann beta -> x }T
T{ gv ann beta gv x app eqv? -> true }T
T{ prop 0 bv lam y app beta prop 0 bv lam y app x app eqv? -> true }T
f x app y app args
T{ prop prop 1 bv lam lam beta -> x }T
T{ prop prop 0 bv lam ann lam beta y eqv? -> true }T
bye
