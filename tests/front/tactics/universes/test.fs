\ Unit tests of universe levels and sorts in statements (statement slice
\ A: src/front/level-syntax.fs, src/front/elab-level.fs, the levels of
\ src/front/reader.fs and the call in src/front/elab-decl.fs), over the S2
\ slice in an authoring run, by the classes of docs/development/
\ TEST_COVERAGE_REVIEW.md:
\ 1. outcomes: each kind of level as written (a universe's name, _, a
\    numeral, + n, max, imax) and of sort (Prop, Sort, Type with a level
\    or none); each refusal (520 for a numeral or an offset above 32, 32
\    for a + of no numeral, 6 for a term in a level's place, 139 nested
\    deeper than 32 or a ninth universe); where a level in a term's place
\    fails (lf-level-culprit); the names levelMVarToParam gives;
\ 2. malformed input: a number, a stale value and a term node are no
\    level; a definition's level hole is not named (139);
\ 3. stack effects (each T{ }T checks the depth);
\ 4. workflows: theorems run as text, their universe parameters' names
\    and order read from the declaration;
\ 5. resources: every heap allocation refused in turn, and room for j
\    more levels or terms, over the sort's elaboration and the naming,
\    and a theorem's and a definition's whole run: the answer or full,
\    never another answer;
\ 6. state: a refused declaration leaves the next one's names from u_1;
\ 7. regression pins: u 1 imax is max u 1 (mkLevelIMax'), u u max is u,
\    the right side of a max elaborated first (its error wins).
\ The terms are checked node for node with pinned Lean by check.py.
\ Nothing here accepts a theorem: only the kernel's check does.
require ../../../support/tester.fs
include ../../../support/heap-watch.fs
include ../../../support/meta-sweeps.fs
require ../../../../src/load/checker.fs
require ../../../../src/load/front.fs
require ../../../../src/cli/check-lf.fs
require ../../../support/tactic-text.fs
decimal

4000000 lf-term-capacity! drop  100000 lf-cref-capacity! drop
T{ s" tests/front/s2-slice.ndjson" true lfc-library-open -> outcome-ok }T
T{ s" tests/front/s2-slice.elab.ndjson" lfc-elab-file! lfc-elab-read lfc-rooms
   -> outcome-ok outcome-ok }T
lf-author-begin
s" axiom here Prop end here" lf-author-text drop   \ lfa-this: a declaration

\ ---- Syntax nodes made directly, each at the place `at` holds.
variable at  0 at !
: node ( kind -- node ) at @ syn-new 0= abort" universes test: no node" ;
: univ ( level -- node ) syn-k-universe node swap syn-a! ;
: num ( n -- node ) syn-k-num node swap syn-a! ;
: hole ( -- node ) syn-k-hole node ;
: var ( -- node ) syn-k-var node 0 syn-a! ;
: plus ( l r -- node ) syn-k-binop node s" HAdd.hAdd" lfa-intern syn-a! lfn-operands ;
: op ( l r tag -- node ) syn-k-level-op node swap syn-a! lfn-operands ;
: lmax ( l r -- node ) lf-level-tag-max op ;
: limax ( l r -- node ) lf-level-tag-imax op ;
: sort ( level succ -- node ) syn-k-sort node swap syn-b! swap syn-a! ;
: param ( c-addr u -- level ) lfa-intern lf-level-param 0= abort" universes test: no param" ;
s" u" param constant pu  s" v" param constant pv  s" w" param constant pw
\ A level's successors and what is under them.
: succs ( level -- n base )
  0 swap begin dup lf-level-tag@ lf-level-tag-succ = while lf-level-first@ swap 1+ swap repeat ;
: parts ( level -- tag first second )
  dup lf-level-tag@ over lf-level-first@ rot lf-level-second@ ;
: lvl ( node -- level ) lf-elab-level ok? 0= abort" universes test: no level" ;
\ The code a refused elaboration recorded, the record cleared.
: err ( node -- code )
  lf-elab-error-reset lf-elab-level nip ok? if 0 else lf-elab-error drop then lf-elab-error-reset ;
: rest? ( c-addr u -- flag ) lf-elab-rest compare 0= ;

\ ---- 1. Outcomes of lf-elab-level.
T{ pu univ lvl -> pu }T
T{ 3 num lvl succs -> 3 0 }T
T{ 0 num lvl -> 0 }T
T{ hole lvl lf-level-mvar? -> true }T
T{ pu univ 2 num plus lvl succs -> 2 pu }T
T{ pu univ 1 num plus 1 num plus lvl succs -> 2 pu }T
T{ pu univ pv univ lmax lvl parts -> lf-level-tag-max pu pv }T
T{ pu univ pv univ limax lvl parts -> lf-level-tag-imax pu pv }T
\ 7. mkLevelMax' and mkLevelIMax': u u max is u, u 1 imax is max u 1.
T{ pu univ pu univ lmax lvl -> pu }T
T{ pu univ 1 num limax lvl parts succs -> lf-level-tag-max pu 1 0 }T
\ Offsets up to 32 are levels; 33 is Lean's 520, with its message.
T{ 32 num lvl succs -> 32 0 }T
T{ pu univ 32 num plus lvl succs -> 32 pu }T
T{ 33 num err -> 520 }T
T{ pu univ 33 num plus err -> 520 }T
T{ lf-elab-error-reset 33 num lf-elab-level nip s"  `33` exceeds maximum offset `32`" rest?
   lf-elab-error-reset -> outcome-invalid true }T
\ u v +: the right side of + must be a numeral (32), at that side.
T{ pu univ pv univ plus err -> 32 }T
T{ lf-elab-error-reset pu univ 7 at ! pv univ 0 at ! plus lf-elab-level 2drop
   lf-elab-error nip lf-elab-error-reset -> 7 }T
\ A term in a level's place (6); the right side first (Lean's foldrM).
T{ pu univ var lmax err -> 6 }T
T{ var pu univ 33 num plus lmax err -> 520 }T
\ Nested deeper than 32: not supported yet (139); 32 is fine.
: pluses ( node n -- node ) 0 ?do 1 num plus loop ;
T{ pu univ 32 pluses lvl succs -> 32 pu }T
T{ pu univ 33 pluses err -> 139 }T
\ The culprit search (lf-level-culprit) looks no deeper than 32: the
\ universe under 32 left-nested maxes of a numeral is found, under 33 it
\ is not looked at, and nothing else fails (-1).
: maxes ( node n -- node ) 0 ?do 1 num lmax loop ;
T{ pu univ dup 32 maxes lf-level-culprit = -> true }T
T{ pu univ 33 maxes lf-level-culprit -> -1 }T

\ ---- lf-elab-sort: Prop and Sort alone Sort 0, Type alone Sort 1.
: sorted ( node -- level ) lf-elab-sort ok? 0= abort" universes test: no sort" lf-term-first@ ;
T{ -1 0 sort sorted -> 0 }T
T{ -1 1 sort sorted succs -> 1 0 }T
T{ pu univ 0 sort sorted -> pu }T
T{ pu univ 1 sort sorted succs -> 1 pu }T
T{ pu univ 1 num plus 1 sort sorted succs -> 2 pu }T
T{ lf-elab-error-reset pu univ pv univ plus 0 sort lf-elab-sort nip ok? lf-elab-error drop
   lf-elab-error-reset -> false 32 }T

\ ---- lf-level-culprit: where Lean's term elaborator fails.
pu univ constant n-u  pv univ constant n-v  pw univ constant n-w
n-u n-v limax constant n-uv  n-u n-v lmax constant n-max
T{ n-u lf-level-culprit -> n-u }T
T{ n-u 1 num plus lf-level-culprit -> n-u }T
T{ n-u 1 num plus 2 num plus lf-level-culprit -> n-u }T
T{ hole n-u lmax lf-level-culprit -> n-u }T
T{ n-u n-v lmax lf-level-culprit -> n-u }T
T{ n-uv lf-level-culprit -> n-uv }T
T{ n-uv n-w lmax lf-level-culprit -> n-uv }T
T{ n-max n-w limax lf-level-culprit n-max = -> false }T

\ ---- level-syntax.fs: the shapes of a level as written.
T{ pu univ lf-level-node? hole lf-level-node? 3 num lf-level-node? var lf-level-node?
   -> true true false false }T
T{ pu univ 1 num plus lf-level-node? 1 num pu univ plus lf-level-node? -> true false }T
T{ pu univ pv univ lmax lf-level-node? hole 2 num plus lf-level-node? -> true true }T
T{ pu univ lf-universe-node? hole lf-universe-node? hole 1 num plus lf-universe-node?
   -> true false false }T
T{ pu univ pv univ lmax lf-universe-node? pu univ 1 num plus lf-universe-node? -> true true }T
T{ pu univ 1 num plus lf-level-add? pu univ lf-level-add? -> true false }T
T{ pu univ dup 1 num plus 2 num plus lf-level-base = -> true }T
\ 2. Values: a syntax item by its node, a universe's name item, never a
\ number or a value no item holds.
: name-item ( -- value ) lfa-kind-name -1 pu lfa-item-new ;
T{ pu univ lfn-value lf-level-value? 3 num lfn-value lf-level-value? -> true false }T
T{ 5 lf-level-value? -99999 lf-level-value? name-item lf-level-value? -> false false true }T
T{ hole lfn-value lf-universe-value? name-item lf-universe-value? 5 lf-universe-value?
   -> false true false }T

\ ---- 5. Resources: the sort's elaboration (levels and the Sort made)
\ and the naming of a hole (a parameter made, the walks' stacks): room
\ for j more terms, then levels, and every heap allocation refused.
: decl0 ( -- decl ) lf-author-count begin 1- dup lfa-library? 0= until lf-author-decl ;
: univs ( -- addr n ) decl0 lf-fdecl-universe-names ;
: univ-is? ( i c-addr u -- flag ) rot univs drop swap cells + @ lf-name-text compare 0= ;
: hole-named ( node -- term outcome )
  0 lfa-this lf-fdecl-universes ! lf-elab-sort ok-then? 0= if no-result exit then
  dup lf-level-mvar-to-param ['] lf-instantiate-mvars ok-apply ;
pu univ 2 num plus pv univ lmax 1 sort constant s-max
hole 1 sort constant s-hole
T{ s-hole hole-named nip univs nip 0 s" u_1" univ-is? -> outcome-ok 1 true }T
T{ s-hole hole-named drop lf-term-first@ succs lf-level-first@ -> 1 s" u_1" lfa-intern }T
\ A hole inside a max: the walk goes into both sides (max u u_1).
pu univ hole lmax 0 sort constant s-max-hole
T{ s-max-hole hole-named drop lf-term-first@ parts lf-level-first@
   -> lf-level-tag-max pu s" u_1" lfa-intern }T
\ An assigned metavariable's value is walked in its place (statement
\ review T2): Sort (max ?a ?c), ?a := ?b, ?b met only through ?a: ?b is
\ u_1, ?c u_2 (Lean's walk instantiates ?a there).
: lmvar ( -- level ) lf-level-mvar-new ok? 0= abort" universes test: no mvar" ;
lmvar constant m-a  lmvar constant m-b  lmvar constant m-c
T{ m-a m-b lf-level-mvar-assign -> outcome-ok }T
: s-assigned ( -- term )
  m-a m-c lf-level-max 0= abort" universes test: no max" lf-term-symbolic-sort drop ;
T{ 0 lfa-this lf-fdecl-universes ! s-assigned lf-level-mvar-to-param -> outcome-ok }T
T{ m-b lf-level-mvar-value drop lf-level-first@ m-c lf-level-mvar-value drop lf-level-first@
   -> s" u_1" lfa-intern s" u_2" lfa-intern }T
T{ s-max ' lf-elab-sort room-sweep swept? s-hole ' hole-named room-sweep swept? -> true true }T
' lf-levels sweep-store-xt !
T{ s-max ' lf-elab-sort room-sweep swept? s-hole ' hole-named room-sweep swept? -> true true }T
' lf-terms sweep-store-xt !
T{ s-hole ' hole-named heap-sweep swept? -> true }T

\ ---- 4. Workflows: theorems as text, their universe parameters.
: ran ( c-addr u -- code ) s" by-rfl" tactic-ran ;
T{ s" universe u u Sort implicit: α α explicit: a a a =" ran univs nip 0 s" u" univ-is?
   -> 0 1 true }T
T{ s" _ Sort implicit: α _ Sort implicit: β α explicit: a β explicit: b a a =" ran
   univs nip 0 s" u_1" univ-is? 1 s" u_2" univ-is? -> 0 2 true true }T
\ A declared u_1 is skipped; a declared order is kept (v before u).
T{ s" universe u_1 _ Sort implicit: β u_1 Sort implicit: α α explicit: a β explicit: b a a ="
   ran 0 s" u_1" univ-is? 1 s" u_2" univ-is? -> 0 true true }T
T{ s" universe v universe u u Sort implicit: α v Sort implicit: β α explicit: a β explicit: b a a ="
   ran 0 s" v" univ-is? 1 s" u" univ-is? -> 0 true true }T
\ Seven declared u_1 .. u_7, all used: the hole is u_8, the last name.
create seven 512 allot  variable seven#
: seven+ ( c-addr u -- ) tuck seven seven# @ + swap move seven# +! ;
: decl+ ( i -- ) s" universe u_" seven+ u>decimal seven+ s"  " seven+ ;
: use+ ( i -- ) s" u_" seven+ dup u>decimal seven+ s"  Sort implicit: x" seven+ u>decimal seven+ s"  " seven+ ;
: seven-text ( n -- c-addr u )
  0 seven# ! dup 1+ 1 ?do i decl+ loop 1+ 1 ?do i use+ loop
  s" _ Sort implicit: y y explicit: z z z =" seven+ seven seven# @ ;
T{ 7 seven-text ran univs nip 7 s" u_8" univ-is? -> 0 8 true }T
\ Eight declared and a hole: a ninth parameter is not supported yet (139).
T{ 8 seven-text ran -> 139 }T
lf-tac-forget
\ 6. The next declaration's names start from u_1 again.
T{ s" _ Type implicit: α α explicit: a a a =" ran 0 s" u_1" univ-is? -> 0 true }T
\ max and imax of holes and numerals are levels when Sort or Type takes
\ them (plan 9.4.8z17 (h)); with a term among the two they stay names
\ (error 1, as before), so do they in kernel form and after '.
: h-ran ( c-addr u -- code ) s" ' h by-exact" tactic-ran ;
T{ s" _ _ max Sort explicit: x Prop explicit: p p explicit: h p" h-ran -> 0 }T
T{ s" 1 2 max 1 + Type explicit: x Prop explicit: p p explicit: h p" h-ran -> 0 }T
T{ s" Prop explicit: q q _ max Sort explicit: x Prop explicit: p p explicit: h p" h-ran
   -> 1 }T
\ With a universe among the two the other may be any value: a term there
\ is no level (6).
T{ s" universe u Prop explicit: q u q max Sort explicit: x Prop explicit: p p explicit: h p"
   h-ran -> 6 }T
\ No Sort or Type takes them: a max of holes and numerals is error 1 at
\ max (Lean's Max.max, not built), an imax Lean's Unknown identifier, and
\ a universe in a max of one Unknown identifier there.
T{ s" _ _ max explicit: x Prop explicit: p p explicit: h p" h-ran -> 1 }T
T{ s" 1 _ imax explicit: x Prop explicit: p p explicit: h p" h-ran -> 455 }T
T{ s" universe u _ 1 max u max explicit: x Prop explicit: p p explicit: h p" h-ran
   -> 455 }T
lf-tac-forget
\ A constant named max (the text's own def): the name's reading, as
\ before, not a level (its arguments' count is not known yet: 73).
: max-text ( -- c-addr u )
  0 tt-text# ! s" def max Nat explicit: a Nat explicit: b Nat := a end max " tt+
  s" theorem t 1 2 max 1 = := by by-rfl end t" tt+ tt-text tt-text# @ ;
T{ lf-author-begin max-text lf-author-text drop lf-author-code -> 73 }T
lf-tac-forget
T{ s" universe u universe v u v max Sort explicit: x Prop explicit: p p explicit: h p" h-ran
   -> 0 }T
T{ s" universe u universe v u v imax Sort explicit: x Prop explicit: p p explicit: h p" h-ran
   -> 0 }T
T{ s" universe u u u ' max Sort explicit: x Prop explicit: p p explicit: h p" h-ran -> 1 }T
T{ lf-author-begin s" kernel-form axiom k universe u universe v u v max Sort end k"
   lf-author-text drop lf-author-code -> 1 }T
lf-tac-forget
\ Another constant after two universes' names is no level operation
\ (lsx-tag finds no tag): Nat is resolved as before, x's type, and u and
\ v are left over (18), where max would have taken them.
T{ s" universe u universe v u v Nat explicit: x Prop explicit: p p explicit: h p" h-ran
   -> 18 }T
lf-tac-forget
\ A level in a term's place: Lean's Unknown identifier (455) at the
\ universe's name, or at imax.
T{ s" universe u u explicit: x Prop explicit: p p explicit: h p" h-ran -> 455 }T
T{ s" universe u universe v u v imax explicit: x Prop explicit: p p explicit: h p" h-ran
   -> 455 }T
lf-tac-forget
\ A Sort's numeral is never taken: 2 Type is 2, then Type (18 here).
T{ s" 2 Type explicit: x Prop explicit: p p explicit: h p" s" ' h by-exact" tactic-ran
   -> 18 }T
lf-tac-forget
\ 2. A definition's level hole: Lean names it after the value, which is
\ not ported, so it is left and refused (139).
T{ lf-author-begin s" def d _ Type := Nat end d" lf-author-text drop lf-author-code -> 139 }T
\ So is one only in a binder's type (statement review D1; it was left to
\ the hand-over's 74, an "invalid" Lean accepts as d.{u_1}).
T{ lf-author-begin s" def d _ Sort explicit: α  α explicit: a  α := a end d" lf-author-text drop
   lf-author-code -> 139 }T
lf-tac-forget
\ A definition with no level hole passes; 5. with every heap allocation
\ refused in turn (the hole's walk too), it ends full, never another answer.
: def-ran ( -- code )
  lf-author-begin s" def d Type := Nat end d" lf-author-text drop lf-author-code ;
: def-full ( x -- code outcome )
  drop def-ran dup full-code? if drop -1 outcome-full else outcome-ok then ;
T{ def-ran -> 0 }T
T{ 0 ' def-full heap-sweep swept? -> true }T
lf-tac-forget
\ The parameters' locals and the re-opened header's new ones (statement
\ re-check T1): the local context with room for j more, every j from 0
\ until the run is accepted; each refused run ends full, never another
\ answer, and the re-open is reached (more than the two parameters'
\ locals refused); the capacity comes back.
variable lroom-fulls  variable lroom-bad
: lroom-text ( -- code outcome )
  s" _ Type explicit: α  α explicit: a  a a =" s" by-rfl" text-full ;
: lroom-runs ( j -- code outcome )
  lf-lctx sweep-room! >r lroom-text r> lf-lctx-capacity! ok? 0= abort" capacity" ;
: lroom-run ( j -- done? )
  lroom-runs outcome-full = if drop 1 lroom-fulls +! false exit then
  if 1 lroom-bad +! then true ;
: lroom-sweep ( -- fulls bad )
  0 lroom-fulls ! 0 lroom-bad ! -1 begin 1+ dup lroom-run until drop
  lroom-fulls @ lroom-bad @ ;
lf-lctx-capacity constant lroom-was
T{ lroom-sweep over 2 > -rot swept? lf-lctx-capacity lroom-was = -> true true true }T
lf-tac-forget
\ An axiom: the declared u_2, then the hole's u_1 (pinned Lean's
\ elabAxiom gives q.{u_2, u_1}; statement review T3).
T{ lf-author-begin
   s" axiom q universe u_2 _ Sort explicit: α u_2 Sort explicit: β α explicit: a a a = end q"
   lf-author-text drop lf-author-code univs nip 0 s" u_2" univ-is? 1 s" u_1" univ-is?
   -> 0 2 true true }T
lf-tac-forget
\ A variable named like a universe parameter hides it (statement review
\ G1): below Sort or Type it is not read as the level yet (139, at the
\ sort, with the reason); the binder alone, after the universe's last
\ use as a level, is fine.
T{ s" universe u Nat explicit: u  u Type explicit: α  α explicit: a  a a =" ran -> 139 }T
T{ s" universe u u Sort explicit: α  Nat explicit: u  α explicit: a  a a =" ran -> 0 }T
\ A term below Type that is no variable (a sort) neither hides a universe
\ nor is a level: Type = Type.
T{ s" Type Type =" ran -> 0 }T
\ Only a variable named like a universe parameter hides it (re-check
\ F-1): x below Type, x Type Prod, is the term x; u there is 139 even
\ when meant as a term (u-universe-as-term.lf), where Lean reads Prod u Type.
T{ s" universe u u Sort implicit: β  Type explicit: x  x Type Prod explicit: p  p p ="
   ran -> 0 }T
T{ s" universe u u Sort implicit: β  Type explicit: u  u Type Prod explicit: p  p p ="
   ran -> 139 }T
lf-tac-forget
\ 5. Whole theorems as text, every heap allocation refused in turn.
: p-names ( x -- code outcome )
  drop s" universe u _ Sort implicit: α u 1 + Type implicit: β α explicit: a a a ="
  s" by-rfl" text-full ;
T{ 0 ' p-names heap-sweep swept? -> true }T
lf-tac-forget
.( universes test.fs: all tests passed) cr
bye
