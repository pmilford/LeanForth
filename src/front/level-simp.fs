\ Level equality and Lean's cheap level simplifications for the front end
\ (plan FE1c; ADR 0021 D6), ports of Lean 4.35.0's Lean/Level.lean:
\ - lf-meta-level= ( a b -- flag outcome ): Level.beq, structural
\   equality (two records of the same tag and parts, compared part by
\   part: the store may hold equal levels twice when it does not share);
\ - lf-meta-never-zero? ( level -- flag outcome ): Level.isNeverZero, a
\   successor reached through either side of a max or the second of an
\   imax;
\ - lf-meta-max ( u v -- w outcome ): mkLevelMax' (mkLevelMaxCore's
\   rules in Lean's order: u == v, a zero side, one side subsuming the
\   other -- an explicit level below the other's offset, or an argument
\   of the other's max -- the same base with the larger offset; else a
\   new max), and lm-simp-max ( u v d -- w outcome ), simpLevelMax',
\   which gives d where mkLevelMax' would make a new node;
\ - lf-meta-imax ( u v -- w outcome ): mkLevelIMax' (v never zero: the
\   max; v zero or u zero: v; u == v: u; else a new imax), and
\   lm-simp-imax, simpLevelIMax';
\ - lf-meta-mk-max and lf-meta-mk-imax ( u v -- w outcome ): Lean's C++
\   mk_max (level.cpp 81-104) and mk_imax (112-123), which its
\   instantiateLevelMVars (the extern lean_instantiate_level_mvars,
\   Lean/MetavarContext.lean:593-599) uses through update_max (308-315)
\   for a max or imax a part of which changes. mk_max differs from
\   mkLevelMax' in its first rule, two explicit levels give the deeper
\   (the first on a tie), and has no rule for an explicit level below
\   the other's offset (max (succ u) 1 stays a max); mk_imax gives v when
\   u is zero or one (imax 1 u is u). Pinned Lean shows both
\   (tests/front/tactics/universes/universes.lean, the lmv theorems);
\ - lf-meta-update ( u v node kept? -- w outcome ): Lean's updateMax! and
\   updateIMax! (Level.lean:575-595), and lf-meta-update-core, its C++
\   update_max (level.cpp 308-315), node rebuilt over parts u v.
\ Equality and isNeverZero keep their pending pairs on a heap stack, so
\ no level's depth needs the host's stacks (plan task 6.2.0).
\ Outcomes: ok; full when the store or the heap has no room. Untrusted.
\ State: the slab ls-pairs, a member of the checker context (ADR 0009);
\ one comparison at a time (none of these words runs inside another).

require ../lib/lib.fs
require ../core/levels.fs

\ Shapes, shared with level-defeq.fs and level-normalize.fs: Lean's
\ getLevelOffset and getOffset, the base under the successors and their
\ number; Lean's == on two leaves, one node or a record of the same fields.
: ld-succ? ( level -- flag ) lf-level-tag@ lf-level-tag-succ = ;
: ld-param? ( level -- flag ) lf-level-tag@ lf-level-tag-param = ;
: ld-pred ( level -- level' ) lf-level-first@ ;
: ld-offset ( level -- base k ) 0 begin over ld-succ? while 1+ swap ld-pred swap repeat ;
: ld-base ( level -- base ) ld-offset drop ;
: ld-record ( level -- addr u ) lf-level-slot /node ;
: ld-same? ( a b -- flag )
  2dup = if 2drop true exit then >r ld-record r> ld-record compare 0= ;

2 cells context-slab: ls-pairs
: ls-push ( a b -- outcome ) ls-pairs slab-2push ;
: ls-pop ( -- a b ) ls-pairs slab-2pop ;
: ls-more? ( -- flag ) ls-pairs slab-count 0> ;
: ls-start ( a b -- outcome ) ls-pairs slab-clear ls-push ;
: ls-tag ( level -- tag ) lf-level-tag@ ;
: ls-zero? ( level -- flag ) ls-tag lf-level-tag-zero = ;
: ls-succ? ( level -- flag ) ls-tag lf-level-tag-succ = ;
: ls-max? ( level -- flag ) ls-tag lf-level-tag-max = ;
: ls-leaf? ( level -- flag ) dup ls-succ? swap ls-tag lf-level-binary-tag? or 0= ;

\ Equality: a pair is equal when it is one node, or its tags agree and
\ so do its fields (a leaf) or its parts (pushed).
: ls-firsts ( a b -- outcome ) lf-level-first@ swap lf-level-first@ swap ls-push ;
: ls-parts ( a b -- same? outcome )
  2dup ls-firsts dup ok? 0= if nip nip false swap exit then
  drop dup ls-succ? if 2drop true outcome-ok exit then
  lf-level-second@ swap lf-level-second@ ls-push true swap ;
: ls-step ( a b -- same? outcome )
  2dup = if 2drop true outcome-ok exit then
  over ls-tag over ls-tag <> if 2drop false outcome-ok exit then
  over ls-leaf? if ld-same? outcome-ok else ls-parts then ;
\ The pairs compared off ls-pairs by slab.fs's slab-2all? (term-eqv.fs's
\ by the same word): until none is left (true), a pair differs (false)
\ or a step fails (false and its outcome).
: lf-meta-level= ( a b -- flag outcome )
  ls-start dup ok? if drop ls-pairs ['] ls-step slab-2all? else false swap then ;

\ isNeverZero: a successor reached through max's sides or imax's second.
: ls-push1 ( level -- outcome ) 0 ls-push ;
: ls-never-max ( level -- false outcome )
  dup lf-level-first@ ls-push1 dup ok? 0= if nip false swap exit then
  drop lf-level-second@ ls-push1 false swap ;
: ls-never-imax ( level -- false outcome ) lf-level-second@ ls-push1 false swap ;
: ls-never-step ( level -- found? outcome )
  dup ls-tag case lf-level-tag-succ of drop true outcome-ok endof
    lf-level-tag-max of ls-never-max endof  lf-level-tag-imax of ls-never-imax endof
    >r drop false outcome-ok r> endcase ;
: ls-never-round ( -- found? outcome ) ls-pop drop ls-never-step ;
: ls-never-run ( -- flag outcome )
  begin ls-more? while ls-never-round dup ok? 0= if nip false swap exit then
  drop if true outcome-ok exit then repeat false outcome-ok ;
: lf-meta-never-zero? ( level -- flag outcome )
  0 ls-start dup ok? if drop ls-never-run else false swap then ;

\ mkLevelMaxCore's rules give a code: the next rule, u, v, or an outcome
\ that ends it (plus lm-ends); mkLevelIMaxCore's may ask for the max.
0 constant lm-next
1 constant lm-u
2 constant lm-v
3 constant lm-max
8 constant lm-ends
: lm-when ( flag outcome code -- code' )
  swap dup ok? if drop and else nip nip lm-ends + then ;
: lm-same ( u v -- u v code ) 2dup lf-meta-level= lm-u lm-when ;
: lm-offset ( level -- k ) ld-offset nip ;
: ls-explicit? ( level -- flag ) ld-base ls-zero? ;
: lm-above? ( u v -- flag )
  dup ls-explicit? if lm-offset swap lm-offset <= else 2drop false then ;
: lm-arg= ( u v part -- u v code )
  >r 2dup swap r> execute swap lf-meta-level= lm-u lm-when ;
: lm-in-max ( u v -- u v code )
  over ls-max? 0= if lm-next exit then
  ['] lf-level-first@ lm-arg= ?dup if exit then ['] lf-level-second@ lm-arg= ;
\ subsumes u v: take u; subsumes v u: take v.
: lm-subsumes ( u v -- u v code ) 2dup lm-above? if lm-u else lm-in-max then ;
\ (A rule run on the pair swapped, v u: its u is v.)
: lm-flip ( code -- code' ) dup lm-u = if drop lm-v then ;
: lm-flipped ( v u code -- u v code' ) lm-flip >r swap r> ;
: lm-subsumed ( u v -- u v code ) swap lm-subsumes lm-flipped ;
: lm-higher ( u v -- code ) lm-offset swap lm-offset <= if lm-u else lm-v then ;
: lm-bases ( u v -- u v code )
  2dup ld-base swap ld-base lf-meta-level= dup ok? 0= if nip lm-ends + exit then
  drop if 2dup lm-higher else lm-next then ;
: lm-zeros ( u v -- u v code )
  over ls-zero? lm-v and ?dup if exit then dup ls-zero? lm-u and ;
: lm-rules ( u v -- u v code )
  lm-same ?dup if exit then lm-zeros ?dup if exit then lm-subsumes ?dup if exit then
  lm-subsumed ?dup if exit then lm-bases ;
: lm-take ( u v code -- w outcome )
  dup lm-ends < if lm-u = if drop else nip then outcome-ok exit then
  lm-ends - nip nip -1 swap ;
\ A rule's code taken, or a new max when none fired.
: lm-or-max ( u v code -- w outcome ) ?dup if lm-take else lf-level-max room-result then ;
: lf-meta-max ( u v -- w outcome ) lm-rules lm-or-max ;
: lm-simp-max ( u v d -- w outcome )
  >r lm-rules ?dup if r> drop lm-take else 2drop r> outcome-ok then ;

\ mkLevelIMaxCore's rules: v never zero, the max; v zero, v; then u
\ passing the left side's test (flag), v; u == v, u. li-take ends a
\ code, the max by xt ( u v -- w outcome ).
: li-right ( u v -- u v code )
  dup lf-meta-never-zero? lm-max lm-when ?dup if exit then dup ls-zero? lm-v and ;
: li-left ( u v flag -- u v code ) lm-v and ?dup if exit then lm-same ;
: li-rules ( u v -- u v code ) li-right ?dup if exit then over ls-zero? li-left ;
: li-take ( u v code xt -- w outcome )
  over lm-max = if nip execute else drop lm-take then ;
\ A rule's code taken (the max by xt), or a new imax when none fired.
: li-or-imax ( u v code xt -- w outcome )
  over if li-take else 2drop lf-level-imax room-result then ;
: lf-meta-imax ( u v -- w outcome ) li-rules ['] lf-meta-max li-or-imax ;
: lm-simp-imax ( u v d -- w outcome )
  >r li-rules ?dup if r> drop ['] lf-meta-max li-take else 2drop r> outcome-ok then ;

\ Lean's C++ mk_max: both explicit, the deeper; equal; a zero side; one
\ side an argument of the other's max (the second's first); same base.
: lk-explicit ( u v -- u v code )
  2dup ls-explicit? swap ls-explicit? and if 2dup lm-higher else lm-next then ;
: lk-in-max ( u v -- u v code ) swap lm-in-max lm-flipped ?dup if exit then lm-in-max ;
: lk-rest ( u v -- u v code )
  lm-same ?dup if exit then lm-zeros ?dup if exit then
  lk-in-max ?dup if exit then lm-bases ;
: lk-rules ( u v -- u v code ) lk-explicit ?dup if exit then lk-rest ;
: lf-meta-mk-max ( u v -- w outcome ) lk-rules lm-or-max ;
\ mk_imax: mkLevelIMaxCore's rules, then a left side one (is_one), v
\ (with u one and v equal, v is never zero: the first rule took it).
: ls-one? ( level -- flag ) ld-offset 1 = swap ls-zero? and ;
: lk-irules ( u v -- u v code ) li-rules ?dup if exit then over ls-one? lm-v and ;
: lf-meta-mk-imax ( u v -- w outcome ) lk-irules ['] lf-meta-mk-max li-or-imax ;

\ Rebuilding node, a max or an imax, over parts u v (kept? when they are
\ its own): Lean's updateMax! and updateIMax! (Level.lean:575-595; when
\ kept simpLevelMax' or simpLevelIMax', else mkLevelMax' or mkLevelIMax')
\ and its C++ update_max (level.cpp 308-315; when kept the node, else
\ mk_max or mk_imax). Each of the three ( u v node -- w outcome ) asks
\ the node whether it is a max or an imax.
: lm-simp ( u v node -- w outcome ) dup ls-max? if lm-simp-max else lm-simp-imax then ;
: lm-make ( u v node -- w outcome ) ls-max? if lf-meta-max else lf-meta-imax then ;
: lk-make ( u v node -- w outcome ) ls-max? if lf-meta-mk-max else lf-meta-mk-imax then ;
: lf-meta-update ( u v node kept? -- w outcome ) if lm-simp else lm-make then ;
: lf-meta-update-core ( u v node kept? -- w outcome )
  if nip nip outcome-ok else lk-make then ;
