\ Tests of the checked environment v0 (ADR 0012; plan task 2.2.2):
\ structural name equality, the input and its marks, environments and
\ their identities, and the rows of ADR 0012's test matrix that need no
\ check-declaration (task 2.2.3), driven by the synthetic check of
\ tests/support/env-cases.fs: row 2 (nothing changes on failure, checked
\ at every step), 3 (names), 4 (universe parameters as far as the
\ environment records and checks them), 5 (handles), 6 (atomicity: fuel at
\ every step, no room, a THROW in the publisher), 7 (axiom sets and
\ provenance), 8 (determinism), the publisher's re-check, corrupted state,
\ and the diagnostics each failure records. Interleaved checks (row 9) are
\ in environment-tasks.fs. Everything runs in the main context, which
\ holds the input (src/core/input.fs), except the serial runs that start in
\ a spare context. The heap is watched, to show that a run frees the
\ contexts it made.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
require ../support/env-cases.fs

\ ---------------------------------------------------------------------------
\ Structural name equality (src/core/name-equal.fs).
T{ n.A n.A lf-name-equal? n.A n.B lf-name-equal? -> true false }T
T{ n.Nat.add n.Nat.add lf-name-equal? n.Nat n.Nat.add lf-name-equal? -> true false }T
T{ n.Nat.add n.A lf-name-equal? 0 0 lf-name-equal? 0 n.A lf-name-equal? -> false true false }T
T{ n.A 999 lf-name-equal? -1 n.A lf-name-equal? -> false false }T
\ A second entry with the same text, made by hand, equals the first:
\ correctness never assumes that equal names share one ID.
: twin ( -- id )
  0 lf-name-tag-str lf-name-new nip >r
  n.A lf-name-slot lf-entry-payload @ r@ lf-name-slot lf-entry-payload !
  1 r@ lf-name-slot lf-entry-length ! r> ;
twin constant n.A-twin
T{ n.A-twin n.A = n.A-twin n.A lf-name-equal? n.A n.A-twin lf-name-equal? -> false true true }T
T{ n.A-twin n.B lf-name-equal? -> false }T
: num ( prefix n -- id ) lf-name-num 0= abort" num" ;
n.A 3 num constant n.A.3
n.A 4 num constant n.A.4
T{ n.A.3 n.A.3 lf-name-equal? n.A.3 n.A.4 lf-name-equal? n.A.3 n.A lf-name-equal? -> true false false }T
\ A name corrupted after the store's audit passed it (ADR 0005 Amendment
\ 1): equality checks both chains (lf-name-chain-ok?). A hand-made A.4
\ whose prefix is pointed forward, at a later twin of A, would walk equal
\ to n.A.4 unchecked; checked it is false. A twin of A whose text runs
\ past the bytes in use is false too.
: hand-num ( n -- id )
  0 lf-name-tag-num lf-name-new nip >r r@ lf-name-slot lf-entry-payload !
  0 r@ lf-name-slot lf-entry-length ! r> ;
4 hand-num constant n.fwd.4
twin constant n.A-later
T{ lf-name-storage-valid? -> true }T
n.A-later n.fwd.4 lf-name-slot lf-entry-prefix !
T{ n.fwd.4 n.A.4 lf-name-equal? n.A.4 n.fwd.4 lf-name-equal? -> false false }T
0 n.fwd.4 lf-name-slot lf-entry-prefix !
lf-name-used @ 1+ n.A-later lf-name-slot lf-entry-length !
T{ n.A-later n.A lf-name-equal? n.A n.A lf-name-equal? -> false true }T
1 n.A-later lf-name-slot lf-entry-length !
T{ n.A-later n.A lf-name-equal? -> true }T
\ A corrupted name store fails closed.
lf-name-count @ constant names-now
names-now 1+ lf-name-count !
T{ n.A n.A lf-name-equal? -> false }T
names-now lf-name-count !
T{ n.A n.A lf-name-equal? -> true }T

\ ---------------------------------------------------------------------------
\ The input. lf-input-add refuses bad records; nothing is added after the
\ input ends; rollback returns scratch to the marks.
lf-input-reset
: try-add ( -- i outcome ) buf lf-input-add ;
: bad-add? ( -- flag ) lf-input-count try-add nip outcome-invalid = swap lf-input-count = and ;
: max-params ( -- ) lf-param-capacity 0 ?do n.u param loop ;
n.A def
T{ 0 buf lf-idecl-name ! bad-add? -> true }T
n.A def 999 buf lf-idecl-name !
T{ bad-add? -> true }T
n.A def 0 buf lf-idecl-kind !
T{ bad-add? -> true }T
n.A def 9 buf lf-idecl-kind !
T{ bad-add? -> true }T
n.A def 3 buf lf-idecl-safety !
T{ bad-add? -> true }T
n.A def 3 buf lf-idecl-hint !
T{ bad-add? -> true }T
n.A def lf-hint-abbrev buf lf-idecl-hint ! 1 buf lf-idecl-height !
T{ bad-add? -> true }T
n.A def lf-hint-regular buf lf-idecl-hint ! -1 buf lf-idecl-height !
T{ bad-add? -> true }T
n.A thm lf-hint-regular buf lf-idecl-hint !
T{ bad-add? -> true }T
n.A def -1 buf lf-idecl-arity !
T{ bad-add? -> true }T
n.A def 0 param
T{ bad-add? -> true }T
n.A def 999 param
T{ bad-add? -> true }T
n.A def 999 buf lf-idecl-type !
T{ bad-add? -> true }T
n.A def -2 buf lf-idecl-value !
T{ bad-add? -> true }T
n.A def lf-hint-regular buf lf-idecl-hint ! 7 buf lf-idecl-height !
T{ try-add -> 0 outcome-ok }T
n.A def max-params
T{ try-add -> 1 outcome-ok }T
T{ lf-input-intact? lf-input-count -> false 2 }T
T{ 0 lf-input-read nip lf-input-rollback -> outcome-invalid outcome-invalid }T
T{ ' lf-input-end rs-checked lf-input-intact? -> outcome-ok true }T
T{ lf-input-end -> outcome-invalid }T
n.B def
T{ try-add lf-input-count -> -1 outcome-invalid 2 }T
T{ 1 lf-input-read nip 2 lf-input-read nip -1 lf-input-read nip -> outcome-ok outcome-invalid outcome-invalid }T
\ Scratch above the marks is rolled back, name bytes included; identities
\ go on.
lf-term-count @ constant terms-then
lf-name-used @ constant bytes-then
\ (A Sort no node has yet, so a new node: the term store gives an equal
\ node back, compact-store plan step S3.)
9999 lf-term-sort 2drop 0 s" scratch" lf-name-str 2drop
T{ lf-term-count @ terms-then 1+ = lf-name-used @ bytes-then > -> true true }T
T{ ' lf-input-rollback rs-checked lf-term-count @ lf-name-used @ -> outcome-ok terms-then bytes-then }T
T{ lf-input-intact? -> true }T
\ Levels and references go back through their own rollbacks, which take
\ the given-back records out of their tables too (review rvS4 M1: before,
\ the tables kept an entry for each and grew with every declaration).
lf-level-table htab-count constant levels-then
lf-cref-table htab-count constant crefs-then
: deep-level ( -- index ) 0 6 0 do lf-level-succ drop loop ;
create new-pair 2 cells allot
deep-level dup new-pair ! lf-level-identity drop new-pair cell+ !
n.A lf-name-generation @ new-pair 1 lf-cref-new drop 2drop
T{ lf-level-table htab-count levels-then > lf-cref-table htab-count crefs-then - -> true 1 }T
T{ lf-input-rollback lf-level-table htab-count lf-cref-table htab-count
   -> outcome-ok levels-then crefs-then }T
\ The name bytes are part of the input: with fewer in use than when
\ loading ended, it is not intact.
lf-name-used @ 1- lf-name-used !
T{ lf-input-intact? lf-input-rollback -> false outcome-invalid }T
lf-name-used @ 1+ lf-name-used !
T{ lf-input-intact? -> true }T
\ The fingerprint covers every input store (records, identities, count and
\ generation below its mark) and the name bytes: changing any of them
\ changes it. A guard against mistakes, not forgery (ADR 0012, amended).
: flip ( addr -- ) dup @ invert swap ! ;
: flip-byte ( addr -- ) dup c@ 1 xor swap c! ;
\ Whether flipping and restoring addr with xt ( addr -- ) changes the print.
: sees? ( addr xt -- flag )
  lf-input-print >r 2dup execute lf-input-print r> <> >r execute r> ;
: generation ( k -- addr ) lf-input-store store-generation ;
: last-record ( k -- addr ) lf-input-marked swap 1- swap store-slot ;
: last-identity ( k -- addr ) lf-input-marked swap 1- swap store-identity ;
T{ 0 generation ' flip sees? 1 generation ' flip sees? 2 generation ' flip sees? -> true true true }T
T{ 3 generation ' flip sees? 4 generation ' flip sees? -> true true }T
T{ 0 last-record ' flip sees? 2 last-record ' flip sees? 4 last-record ' flip sees? -> true true true }T
T{ 0 last-identity ' flip sees? 4 last-identity ' flip sees? -> true true }T
T{ lf-name-bytes ' flip-byte sees? lf-input-print lf-input-fingerprint = -> true true }T
\ Loading cannot end with the name bytes out of range.
lf-input-reset n.A def add
lf-name-used @ constant used-now
lf-name-byte-room 1+ lf-name-used !
T{ lf-input-end lf-input-sealed? -> outcome-invalid false }T
used-now lf-name-used !
T{ lf-input-end lf-input-intact? -> outcome-ok true }T
\ A rollback below an input mark breaks the input: it is no longer intact
\ and nothing can be rolled back; restoring the count mends it.
lf-term-count @ 1- lf-term-count !
T{ lf-input-intact? lf-input-rollback -> false outcome-invalid }T
lf-term-count @ 1+ lf-term-count !
T{ lf-input-intact? -> true }T
\ The input store holds lf-input-capacity declarations.
lf-input-reset
T{ lf-input-intact? -> false }T
: fill-input ( -- n ) 0 begin n.A def try-add nip ok? while 1+ repeat ;
T{ fill-input lf-input-count -> lf-input-capacity lf-input-capacity }T
T{ try-add -> -1 outcome-full }T

\ ---------------------------------------------------------------------------
\ Environments: made only over an intact input; identities grow; free and
\ use refuse what is not a live environment.
lf-input-reset
T{ 8 lf-env-new -> 0 outcome-invalid }T
main-input
T{ -1 lf-env-new max-n lf-env-new -> 0 outcome-invalid 0 outcome-invalid }T
\ No fixed limit on the pool (plan task 6.2.0): room for more than the
\ old most, 65,536.
T{ 65537 lf-env-new swap lf-env-free -> outcome-ok outcome-ok }T
lf-env-serial @ constant serial-before
T{ 8 ' lf-env-new rs-checked swap constant env-a -> outcome-ok }T
lf-env-serial @ constant id-a
T{ id-a serial-before 1+ = env-a lf-envh-identity @ id-a = -> true true }T
T{ env-a lf-env-length env-a lf-envh-allowed @ env-a lf-envh-mode @ -> main-count lf-allowlist-bits lf-mode-final }T
\ Every slot starts not final with outcome invalid, never ok (the round-4
\ review's L4), though nothing reads a slot before it is final.
: slot-unpublished? ( env d -- flag )
  swap lf-env-slot dup lf-slot-open? swap lf-slot-outcome @ outcome-invalid = and ;
: env-unpublished? ( env -- flag )
  true over lf-env-length 0 ?do over i slot-unpublished? and loop nip ;
T{ env-a env-unpublished? -> true }T
create not-env 64 cells allot  not-env 64 cells erase
T{ 0 lf-env-use not-env lf-env-use not-env lf-env-free 0 lf-env-free -> outcome-invalid outcome-invalid outcome-invalid outcome-invalid }T
T{ env-a ' lf-env-use rs-checked lf-env env-a = -> outcome-ok true }T
\ Only a session's environment grows: here the input may be lent to parallel checks, which
\ may read a pool's block that a grown environment would free (lf-pool-alone).
T{ lf-input-session lf-input-fingerprint lf-env-grow env-a lf-envh-grown @ -> 0 outcome-invalid 0 }T
\ A record with identity 0, as lf-env-free leaves one, is not live (E3):
\ use and free refuse it and change nothing. A test cannot read freed
\ memory, so it copies env-a and clears the copy's identity; with env-a's
\ identity the same copy is live, so only the identity decides.
main-count lf-env-bytes constant env-a-size
\ The copy gets pool blocks of its own (dependencies and lookups), so
\ that freeing it frees none of env-a's.
: own-block ( env field -- env )
  8 lf-pool-block ok? 0= abort" pool" swap >r over r> execute ! ;
: own-pool ( env -- env ) ['] lf-envh-pool own-block ['] lf-envh-looks own-block ;
: env-copy ( identity -- env )
  env-a-size allocate throw env-a over env-a-size move tuck lf-envh-identity ! own-pool ;
\ Free env: by lf-env-free when it accepts, else here.
: copy-free ( env -- outcome ) dup lf-env-free dup ok? if nip else swap free throw then ;
T{ 0 env-copy dup lf-env-use swap free throw lf-env env-a = -> outcome-invalid true }T
T{ 0 env-copy copy-free lf-env env-a = -> outcome-invalid true }T
T{ id-a env-copy dup lf-env-use swap copy-free lf-env env-a = -> outcome-ok outcome-ok false }T
T{ lf-env env-a lf-env-use lf-env env-a = -> 0 outcome-ok true }T
T{ 0 lf-env-outcome 0 lf-env-handle -> outcome-invalid 0 -1 outcome-invalid }T

\ ---------------------------------------------------------------------------
\ Rows 2 and 3: the main input, checked step by step. Every outcome is
\ reached, every step changes only its own slot and never the input, a
\ failure appends nothing, and the verdicts follow N1, N2 and K5.
T{ ' syn-check main-count checked-run step-failures @ -> 0 }T
T{ main-count verdicts-match? -> true }T
\ Dependencies, ascending and distinct, and the pool holds them in order.
: deps ( d -- first count ) slot@ dup lf-slot-deps @ swap lf-slot-count @ ;
: dep ( k -- d ) pool store-slot @ ;
T{ 1 deps 8 deps 23 deps 26 deps -> 0 1 1 2 3 3 6 1 }T
T{ 0 dep 1 dep 2 dep 3 dep 4 dep 5 dep 6 dep -> 0 0 1 1 11 21 24 }T
T{ pool-count 0 deps -> 7 0 0 }T
\ An accepted record is the input declaration, copied whole; a failed one
\ holds only its state and outcome.
: same-decl? ( d -- flag ) dup slot@ lf-slot-decl swap lf-input-decl /lf-idecl tuck compare 0= ;
T{ 0 same-decl? 11 same-decl? 23 same-decl? -> true true true }T
T{ 2 slot@ lf-slot-decl lf-idecl-name @ 3 slot@ lf-slot-count @ -> 0 0 }T
\ Nothing is ever reported as accepted that was not: handles exist only
\ for accepted slots.
: accepted-handles? ( -- flag )
  true main-count 0 ?do i lf-env-handle nip nip ok? i expected@ ok? = and loop ;
T{ accepted-handles? -> true }T
\ Lookups in a view of the whole environment.
T{ lf-env-view -> outcome-ok }T
T{ n.A lf-env-lookup n.B lf-env-lookup n.C lf-env-lookup -> 0 outcome-ok 1 outcome-ok 8 outcome-ok }T
T{ n.D lf-env-lookup n.F lf-env-lookup n.Z lf-env-lookup -> -1 outcome-unknown -1 outcome-unsupported -1 outcome-rejected }T
T{ n.X lf-env-lookup n.Nat lf-env-lookup n.A-twin lf-env-lookup -> 24 outcome-ok -1 outcome-rejected 0 outcome-ok }T
T{ 999 lf-env-lookup 0 lf-env-lookup -> -1 outcome-invalid -1 outcome-rejected }T
T{ n.A 27 lf-env-ready? n.A -1 lf-env-ready? n.A 28 lf-env-ready? 999 5 lf-env-ready? -> true false false false }T
\ A view is not a check: no N2, parameters or publication.
T{ lf-env-own-name n.u lf-env-param? lf-env-own-params -> outcome-invalid outcome-invalid outcome-invalid }T
T{ lf-env-hand-over -> outcome-invalid true }T
\ Without any snapshot, nothing is published and the hand-over is a fault,
\ whichever slots are final.
lf-env-clear
T{ 0 slot@ lf-slot-final? lf-env-hand-over -> true outcome-invalid true }T
T{ 5 true ?keep 5 false ?keep -> 5 true false }T

\ ---------------------------------------------------------------------------
\ Row 4: universe parameters, as far as the environment records and checks
\ them. Slot 0 is A.{u}, 11 is J.{u v}, 23 is T.{v u}, 1 has none.
lf-env-view drop
: param@ ( params k -- name ) cells + @ ;
: two-params ( d -- n first second outcome )
  lf-env-params >r over 0 param@ rot 1 param@ r> ;
T{ 0 lf-env-params rot @ -rot -> n.u 1 outcome-ok }T
T{ 11 two-params -> 2 n.u n.v outcome-ok }T
T{ 23 two-params -> 2 n.v n.u outcome-ok }T
T{ 1 lf-env-params -> 1 slot@ lf-slot-decl lf-idecl-params@ drop 0 outcome-ok }T
\ L1: zero, exact, too few and too many levels.
T{ 0 0 lf-env-arity? 1 0 lf-env-arity? 2 0 lf-env-arity? -> outcome-rejected outcome-ok outcome-rejected }T
T{ 1 11 lf-env-arity? 2 11 lf-env-arity? 3 11 lf-env-arity? -> outcome-rejected outcome-ok outcome-rejected }T
T{ 0 1 lf-env-arity? 1 1 lf-env-arity? -> outcome-ok outcome-rejected }T
\ Parameters of a declaration that was not accepted are not readable.
T{ 2 lf-env-params 1 2 lf-env-arity? 99 lf-env-params -> 0 0 outcome-invalid outcome-invalid 0 0 outcome-invalid }T

\ ---------------------------------------------------------------------------
\ Row 5: handles. Environment B checks the same input; slot 23 is
\ checked there with its snapshot open.
T{ 0 lf-env-handle 23 lf-env-handle 2 lf-env-handle -> id-a 0 outcome-ok id-a 23 outcome-ok 0 -1 outcome-invalid }T
8 fresh-env
lf-env constant env-b
lf-env-serial @ constant id-b
T{ id-b id-a > -> true }T
' syn-check 23 checked-run
T{ step-failures @ 23 lf-env-begin -> 0 outcome-ok }T
\ Old handles stay valid in later snapshots.
T{ id-b 0 lf-env-handle? id-b 1 lf-env-handle? id-b 21 lf-env-handle? -> outcome-ok outcome-ok outcome-ok }T
\ From another environment, from the future (d = i and d > i), to a
\ rejected or undecided declaration, forged numbers.
T{ id-a 0 lf-env-handle? id-b 23 lf-env-handle? id-b 24 lf-env-handle? -> outcome-invalid outcome-invalid outcome-invalid }T
T{ id-b 2 lf-env-handle? id-b 3 lf-env-handle? id-b 16 lf-env-handle? -> outcome-invalid outcome-invalid outcome-invalid }T
T{ id-b -1 lf-env-handle? id-b 999 lf-env-handle? 0 0 lf-env-handle? -> outcome-invalid outcome-invalid outcome-invalid }T
T{ id-b 1+ 0 lf-env-handle? max-n 0 lf-env-handle? -> outcome-invalid outcome-invalid }T
\ The open check of 23: its lookups see only slots below it.
T{ lf-env-own-name n.Y lf-env-lookup n.X lf-env-lookup -> outcome-ok -1 outcome-rejected -1 outcome-rejected }T
T{ n.u lf-env-param? n.v lf-env-param? n.w lf-env-param? -> outcome-ok outcome-ok outcome-rejected }T
T{ lf-env-own-params 999 lf-env-param? -> outcome-ok outcome-invalid }T
\ Depending: only accepted slots below 23, each once, kept ascending.
T{ 21 lf-env-depend 1 lf-env-depend 11 lf-env-depend 1 lf-env-depend -> outcome-ok outcome-ok outcome-ok outcome-ok }T
T{ lf-cand-count@ 0 lf-cand-dep @ 1 lf-cand-dep @ 2 lf-cand-dep @ -> 3 1 11 21 }T
T{ 2 lf-env-depend 23 lf-env-depend 24 lf-env-depend -1 lf-env-depend -> outcome-invalid outcome-invalid outcome-invalid outcome-invalid }T
T{ lf-cand-count@ -> 3 }T
\ The check finishes and is published; slot 23 is final with its record.
outcome-ok lf-env-finish
T{ lf-env-hand-over lf-input-rollback -> outcome-ok false outcome-ok }T
T{ 23 deps nip 23 same-decl? -> 3 true }T
\ The publisher's pool mark is in the environment's header.
T{ lf-env lf-envh-pub-mark mark-store @ pool = -> true }T
\ Publishing twice, beginning a final slot: refused, nothing changes.
env-digest constant digest-b
T{ lf-env-hand-over 23 lf-env-begin lf-env-hand-over env-digest digest-b = -> outcome-invalid true outcome-invalid outcome-invalid true true }T
\ A freed environment: its handles fail in a new one made at once, and
\ its snapshot is gone.
T{ 24 lf-env-begin lf-env lf-env-free lf-env -> outcome-ok outcome-ok 0 }T
T{ id-b 0 lf-env-handle? lf-env-own-name lf-env-hand-over -> outcome-invalid outcome-invalid outcome-invalid true }T
8 fresh-env
lf-env-serial @ constant id-c
' syn-check 5 checked-run
T{ 5 lf-env-begin id-b 0 lf-env-handle? id-c 0 lf-env-handle? -> outcome-ok outcome-invalid outcome-ok }T
env-free
T{ env-a lf-env-free -> outcome-ok }T
\ A check started before a slot it needs is final ends invalid, and reads
\ nothing of that slot.
8 fresh-env
lf-env-serial @ constant id-e
' syn-check 1 checked-run
T{ 8 lf-env-begin id-e 0 lf-env-handle? id-e 1 lf-env-handle? 1 lf-env-depend -> outcome-ok outcome-ok outcome-invalid outcome-invalid }T
T{ n.B lf-env-lookup lf-env-own-name 1 lf-env-params -> -1 outcome-invalid outcome-invalid 0 0 outcome-invalid }T
T{ ' syn-check 8 checked-step ' syn-check 4 checked-step -> outcome-invalid outcome-invalid }T
env-free
\ A check whose later slots are already final, as a parallel run may
\ leave them: it reads none of them, by handle, dependency or name.
: all-but-8 ( -- ) main-count 0 ?do i 8 <> if ['] syn-check i checked-step drop then loop ;
8 fresh-env
lf-env-serial @ constant id-d
all-but-8
T{ 8 lf-env-begin id-d 11 lf-env-handle? id-d 21 lf-env-handle? id-d 1 lf-env-handle? -> outcome-ok outcome-invalid outcome-invalid outcome-ok }T
T{ n.J lf-env-lookup 11 lf-env-depend 11 lf-env-params -> -1 outcome-rejected outcome-invalid 0 0 outcome-invalid }T
T{ 2 11 lf-env-arity? n.X lf-env-lookup -> outcome-invalid -1 outcome-rejected }T
\ ... nor by its results (G-P4), which it reads below it as any view.
T{ 11 lf-env-outcome 21 lf-env-axioms 11 lf-env-handle nip nip -> outcome-invalid 0 outcome-invalid outcome-invalid }T
T{ 1 lf-env-outcome 1 lf-env-axioms 1 lf-env-handle nip nip -> outcome-ok 0 outcome-ok outcome-ok }T
T{ ' syn-check 8 checked-step main-count verdicts-match? -> outcome-ok true }T
env-free

\ ---------------------------------------------------------------------------
\ The stamp (docs/design/KERNEL_VALIDITY_CHECKS.md, slice 1): lf-env-begin's
\ full check holds the environment in the candidate (lf-env-held@), and inside the
\ check lf-env-ours answers from it while the environment's address and
\ identity and the input's fingerprint match; any mismatch runs the full
\ check. The finish, a clear (every begin and view) and the hand-over drop
\ it, so every publication runs the full check.
require ../support/store-faults.fs
: ours? ( -- flag ) lf-env-ours dup if nip then ;
8 fresh-env
lf-env constant env-s
lf-input-count lf-env-bytes constant env-s-bytes   \ its block's size
env-s lf-envh-identity @ constant id-s
' syn-check 3 checked-run
T{ lf-env-held@ 3 lf-env-begin lf-env-held@ env-s = -> 0 outcome-ok true }T
T{ outcome-ok lf-env-finish lf-env-held@ -> 0 }T
T{ 3 lf-env-begin lf-env-clear lf-env-held@ -> outcome-ok 0 }T
T{ 3 lf-env-begin lf-env-view lf-env-held@ -> outcome-ok outcome-ok 0 }T
T{ 3 lf-env-begin 0 lf-env-begin lf-env-held@ -> outcome-ok outcome-invalid 0 }T
\ A spent context's begin holds nothing; a finish with any outcome and a
\ THROW's lf-env-thrown drop the stamp. unspend mends the spent flag.
: unspend ( -- ) false lf-env-worker lf-worker-spent ! ;
T{ lf-env-spend 3 lf-env-begin lf-env-held@ unspend -> outcome-invalid 0 }T
T{ 3 lf-env-begin drop outcome-rejected lf-env-finish lf-env-held@ -> 0 }T
T{ 3 lf-env-begin drop -1 lf-env-thrown lf-env-held@ unspend -> 0 }T
T{ 3 lf-env-begin 4 lf-env-hand-over-at lf-env-held@ -> outcome-ok outcome-invalid true 0 }T
\ Inside the check the stamp answers. Each fact below, broken after the
\ begin, is one only the full check reads (the input's term seal, the
\ identity serial, the pool's seal), so lf-env-ours still gives the
\ environment; the hand-over runs the full check, even with no finish
\ before it (the design review's finding 1): invalid, nothing written,
\ the diagnostic of today. Each xt ( -- ) breaks its fact, and mends it.
: serial-flip ( -- ) lf-env-serial flip ;
: pool-flip ( -- ) env-s lf-env-pool seal-flip ;
: broken-exit ( xt -- inside? outcome fault? final? code )
  3 lf-env-begin drop dup execute ours? lf-env-hand-over 2>r swap execute 2r>
  3 slot@ lf-slot-final? lf-diag-code@ ;
T{ ' term-seal-flip broken-exit -> true outcome-invalid true false lf-diag-no-snapshot }T
T{ ' serial-flip broken-exit -> true outcome-invalid true false lf-diag-no-snapshot }T
T{ ' pool-flip broken-exit -> true outcome-invalid true false lf-diag-no-snapshot }T
\ After the finish the full check runs again, and so it does at the step's
\ and the scheduler's exit.
: finished-exit ( -- inside? outcome fault? final? )
  3 lf-env-begin drop term-seal-flip outcome-ok lf-env-finish ours?
  3 lf-env-hand-over-at term-seal-flip 3 slot@ lf-slot-final? ;
T{ finished-exit -> false outcome-invalid true false }T
\ A check of 3 that begins 4 instead: its exit finds the snapshot moved,
\ and nothing is published (fx9-env-still-always).
: begins-4 ( -- ) 4 lf-env-begin drop outcome-ok lf-env-finish ;
T{ ' begins-4 3 lf-env-step 3 slot@ lf-slot-final? 4 slot@ lf-slot-final? -> outcome-invalid true false false }T
T{ lf-diag@ nip -> 3 lf-recheck-moved lf-diag-recheck }T
\ A mismatch runs the full check and gives today's answer: another
\ environment current, the held one's identity changed, the input reset or
\ replaced (as a test may, outside a job, in the middle of a check). A
\ stamp left set, as a THROW out of a check caught by a plain CATCH leaves
\ it (env-import.fs's replayed?), is harmless for the same reason, and the
\ next begin drops it first.
8 lf-env-new drop constant env-t
T{ 3 lf-env-begin env-t lf-env-use ours? -> outcome-ok outcome-ok false }T
T{ env-s lf-env-use ours? -> outcome-ok true }T
T{ 0 env-s lf-envh-identity ! ours? id-s env-s lf-envh-identity ! ours? -> false true }T
: stamp-and-throw ( -- ) 3 lf-env-begin drop -79 throw ;
T{ ' stamp-and-throw catch lf-env-held@ env-s = ours? -> -79 true true }T
T{ lf-input-reset lf-env-held@ env-s = ours? -> true false }T
main-input
T{ lf-env-held@ env-s = ours? -> true false }T
\ A new environment made where env-s was (heap-watch.fs's heap-keep gives
\ its record's block again, since the host's allocator reuses it or not
\ by the heap's layout; the row checks the address is reused, so it
\ cannot silently stop testing this): not the one held.
env-s env-s-bytes heap-keep  env-t lf-env-free drop env-free
8 fresh-env
T{ lf-env env-s = lf-env-held@ env-s = ours? -> true true false }T
T{ 3 lf-env-begin lf-env-held@ lf-env = -> outcome-ok true }T
lf-env-clear

\ The stamp outside a check (slice 1b): lf-env-steady holds it for the word it
\ runs, in a view as in a replay, and for that alone, also when it throws.
: held? ( -- flag ) lf-env-held@ 0<> ;
T{ lf-env-view held?  ' held? lf-env-steady  held? -> outcome-ok false true false }T
T{ 5 7 ' - lf-env-steady -> -2 }T
: held-throw ( -- ) held? if -79 else -80 then throw ;
T{ ' held-throw ' lf-env-steady catch nip held? -> -79 false }T
\ Inside, the stamp answers; a fact that breaks there is seen by the first
\ question after the end. Broken before, no stamp is held at all, and each
\ question is asked in full and refused.
: left-broken ( xt -- inside? ) execute ours? ;
: broken-in ( xt -- inside? after? mended? )
  dup >r ['] left-broken lf-env-steady ours? r> execute ours? ;
T{ ' term-seal-flip broken-in  ' serial-flip broken-in  ' pool-flip broken-in
   -> true false true true false true true false true }T
: broken-before ( xt -- held? ours? )
  dup >r execute ['] held? lf-env-steady ['] ours? lf-env-steady r> execute ;
T{ ' term-seal-flip broken-before  ' serial-flip broken-before  ' pool-flip broken-before
   -> false false false false false false }T
\ A clear, another view and a whole check inside drop it: what follows
\ there is asked in full, and nothing is held after.
: cleared ( -- held? ours? ) lf-env-clear held? ours? ;
: viewed ( -- outcome held? ours? ) lf-env-view held? ours? ;
: checked ( -- outcome held? held? ours? )
  3 lf-env-begin held? outcome-ok lf-env-finish held? ours? ;
T{ ' cleared lf-env-steady held?  lf-env-view -> false false false outcome-ok }T
T{ ' viewed lf-env-steady held? -> outcome-ok false true false }T
T{ ' checked lf-env-steady held?  lf-env-view -> outcome-ok true false true false outcome-ok }T
\ Another environment, or another identity, is not the one held.
8 lf-env-new drop constant env-u
lf-env constant env-v   env-v lf-envh-identity @ constant id-v
: used ( -- outcome ours? outcome ) env-u lf-env-use ours? env-v lf-env-use ;
: renamed ( -- ours? ) 0 env-v lf-envh-identity ! ours? id-v env-v lf-envh-identity ! ;
T{ ' used lf-env-steady ours? -> outcome-ok false outcome-ok true }T
T{ ' renamed lf-env-steady ours? -> false true }T
\ In a check, and in another bracket, the stamp is the outer one's: it stays
\ until that ends.
: nested ( -- held? held? ) ['] held? lf-env-steady held? ;
: nested-throw ( -- n held? ) ['] held-throw ['] lf-env-steady catch nip held? ;
T{ ' nested lf-env-steady held?  ' nested-throw lf-env-steady held? -> true true false -79 true false }T
T{ 3 lf-env-begin nested outcome-ok lf-env-finish held? -> outcome-ok true true false }T
\ The input reset inside: another fingerprint, so no stamp.
: reset ( -- ours? ) lf-input-reset ours? ;
T{ lf-env-view ' reset lf-env-steady held? -> outcome-ok false false }T
main-input
env-u lf-env-free drop env-free

\ ---------------------------------------------------------------------------
\ Row 6: atomicity. Fuel: declaration 23 needs 5 units (audit, own name,
\ three uses); with less it is exhausted at every step and publishes
\ nothing, with 5 it is accepted.
: fuel-trial ( n -- outcome )
  23 fuel 8 fresh-env ['] syn-check main-count checked-run 23 lf-env-outcome env-free ;
: fuel-trials ( -- flag ) true 5 0 ?do i fuel-trial outcome-exhausted = and loop ;
T{ fuel-trials step-failures @ -> true 0 }T
T{ 5 fuel-trial step-failures @ -> outcome-ok 0 }T
1000 23 fuel
\ A pool that starts small grows (plan task 6.2.0): with room for one
\ dependency, or none, every declaration gets the verdict it gets with
\ room for eight, and the pool holds all seven dependencies.
1 fresh-env
T{ ' syn-check main-count checked-run step-failures @ main-count verdicts-match? -> 0 true }T
T{ pool-count -> 7 }T
env-free
0 fresh-env
T{ ' syn-check main-count checked-run step-failures @ main-count verdicts-match? -> 0 true }T
T{ pool-count -> 7 }T
env-free
\ A THROW in the publisher before the final mark: the step is a fault, the
\ slot is not final and cleared (outcome invalid, every other field zero),
\ the pool rolled back, nothing else changed, the input unchanged.
variable throw-at
: throw-hook ( -- ) lf-env-limit throw-at @ = if -77 throw then ;
: cleared? ( d -- flag )
  dup slot@ dup lf-slot-state @ 0= swap lf-slot-outcome @ outcome-invalid = and
  swap slot-tail cells-zero? and ;
: throw-step ( d -- flag )
  ['] syn-check over lf-env-step true = swap outcome-invalid = and swap cleared? and ;
: unchanged? ( -- flag )
  changed 0= pool-digest pool-before @ = and input-digest input-before @ = and ;
: throw-trial ( d -- flag )
  dup throw-at ! 8 fresh-env ['] syn-check over checked-run snap
  throw-step unchanged? and env-free ;
' throw-hook is lf-env-before-final
T{ 8 throw-trial 23 throw-trial 2 throw-trial 0 throw-trial -> true true true true }T
\ The serial run stops there, the context not spent: the check did not
\ throw.
8 throw-at ! 8 fresh-env
T{ ' syn-check ' main-maker lf-env-run lf-env-view lf-env-spent? -> outcome-invalid outcome-ok false }T
T{ 7 lf-env-outcome 8 lf-env-outcome 9 lf-env-outcome -> outcome-rejected outcome-invalid outcome-invalid }T
' lf-env-no-fault is lf-env-before-final
\ The slot can be published once the fault is gone.
T{ ' syn-check 8 lf-env-step lf-env-view 8 lf-env-outcome -> outcome-ok false outcome-ok outcome-ok }T
env-free
\ A pool that cannot be marked is a fault, with nothing written
\ (white-box: lf-env-hand-over finds the pool sound before it marks it).
8 fresh-env
' syn-check 1 checked-run
1 lf-env-begin drop syn-check
pool-count constant pool-then
pool store-capacity @ 1+ pool store-count !
T{ 1 slot@ lf-env-guarded 1 slot@ lf-slot-final? -> outcome-invalid true false }T
pool-then pool store-count !
T{ lf-env-hand-over 1 slot@ lf-slot-final? lf-input-rollback -> outcome-ok false true outcome-ok }T
env-free
\ A pool room lf-pool-plan? refuses: the memory is freed, nothing is made.
T{ main-count lf-env-bytes allocate throw -1 swap lf-env-made -> 0 outcome-invalid }T
\ Inside a job (lf-owner set, as job-run sets it) nothing makes, chooses,
\ frees or publishes an environment (G-P1); environment-tasks.fs does the
\ same in real jobs.
8 fresh-env
0 lf-env-begin drop syn-check
1 lf-owner !
T{ 8 lf-env-new lf-env lf-env-use lf-env lf-env-free -> 0 outcome-invalid outcome-invalid outcome-invalid }T
T{ lf-env-hand-over ' syn-check 1 lf-env-step -> outcome-invalid true outcome-invalid true }T
T{ ' syn-check ' main-maker lf-env-run -> outcome-invalid }T
0 lf-owner !
T{ 0 slot@ lf-slot-final? lf-env-hand-over 0 slot@ lf-slot-final? -> false outcome-ok false true }T
T{ lf-input-rollback -> outcome-ok }T
env-free
\ Inside a job, every internal word that writes shared state throws
\ lf-env-refused before writing, and lf-env-ready? says false (L4). Slot
\ 1 is published, so its dependency is in the pool above the publisher's
\ last mark, where an unguarded lf-env-unpublish would roll it back.
: refused? ( ior -- flag ) lf-env-refused = ;
\ The header too, which holds the publisher's pool mark.
: header-digest ( -- h ) 0 lf-env /lf-env 1 cells / digest-cells ;
8 fresh-env
' syn-check 2 checked-run
lf-env-serial @ constant serial-then
env-digest constant digest-then
header-digest constant header-then
2 lf-env-begin drop syn-check
1 lf-owner !
T{ 2 slot@ -77 ' lf-env-unpublish catch nip nip refused? -> true }T
T{ 1 slot@ -77 ' lf-env-unpublish catch nip nip refused? -> true }T
T{ 2 slot@ ' lf-env-guarded catch nip refused? 2 slot@ ' lf-env-write catch nip refused? -> true true }T
T{ 2 slot@ outcome-ok ' lf-env-final catch nip nip refused? -> true }T
T{ 0 0 2 slot@ ' lf-slot-fill catch nip nip nip refused? 0 2 slot@ ' lf-slot-input! catch nip nip refused? -> true true }T
T{ 0 2 slot@ ' lf-span-fill catch nip nip refused? 2 slot@ outcome-ok ' lf-span-outcome! catch nip nip refused? -> true true }T
T{ 2 slot@ ' lf-span-final! catch nip refused? 2 slot@ ' lf-slot-clear catch nip refused? -> true true }T
T{ 2 slot@ ' lf-span-clear catch nip refused? -> true }T
T{ 2 slot@ ' lf-slot-sets! catch nip refused? 0 2 slot@ ' lf-slot-deps! catch nip nip refused? -> true true }T
T{ 7 pool ' lf-pool-put catch nip nip refused? -> true }T
T{ lf-env ' lf-env-forget catch nip refused? lf-env ' lf-env-fields catch nip refused? -> true true }T
T{ lf-env ' lf-env-identity+ catch nip refused? 8 lf-env ' lf-env-made catch nip nip refused? -> true true }T
T{ 2 slot@ ' lf-slot-invalid! catch nip refused? lf-env ' lf-env-unpublished catch nip refused? -> true true }T
T{ n.A 1 lf-env-ready? -> false }T
\ The undo words (M1): undoing the open slot 2 or the final slot 1 is
\ refused; ending a publication of 2 is refused before it records
\ anything, and of the final slot 1 too; marking the pool is refused.
: marked-ior ( -- ior ) ['] lf-env-marked? catch dup 0= if nip then ;
T{ 2 slot@ ' lf-env-undo catch nip refused? 1 slot@ ' lf-env-undo catch nip refused? -> true true }T
lf-diag-clear
T{ outcome-ok 2 slot@ ' lf-env-unfinished catch nip nip refused? lf-diag-code@ -> true lf-diag-none }T
T{ outcome-ok 1 slot@ ' lf-env-ended catch nip nip refused? marked-ior refused? -> true true }T
0 lf-owner !
T{ n.A 1 lf-env-ready? env-digest digest-then = pool-count lf-env-serial @ serial-then = -> true true 1 true }T
T{ header-digest header-then = 1 slot@ lf-slot-accepted? -> true true }T
T{ lf-env lf-envh-identity @ serial-then = lf-env-hand-over lf-input-rollback -> true outcome-rejected false outcome-ok }T
\ Outside a job too, a final slot never changes: undoing it, or ending a
\ publication into it as unfinished, aborts and changes nothing.
env-digest constant digest-final
T{ 1 slot@ ' lf-env-undo catch nip outcome-ok 2 slot@ ' lf-env-unfinished catch nip nip -> -2 -2 }T
T{ env-digest digest-final = pool-count 1 slot@ lf-slot-accepted? 2 slot@ lf-slot-final? -> true 1 true true }T
env-free
\ A check the serial driver runs holds the check owner token (G-P1, as
\ amended): inside it nothing publishes, steps or runs, makes, chooses
\ or frees an environment or a context, no internal word writes, and
\ readiness says false. This check of 2 tries each, records the answers,
\ then checks as usual; the step and the verdict are as before, and the
\ task's own token and context come back.
create answers 28 cells allot
: answer! ( x k -- ) cells answers + ! ;
: answer@ ( k -- x ) cells answers + @ ;
: try-public ( -- )
  lf-env-hand-over 1 answer! 0 answer!  ['] syn-check 3 lf-env-step 3 answer! 2 answer!
  ['] syn-check ['] main-maker lf-env-run 4 answer!  8 lf-env-new 6 answer! 5 answer!
  lf-env lf-env-use 7 answer!  lf-env lf-env-free 8 answer! ;
: try-inside ( -- )
  n.A 1 lf-env-ready? 9 answer!  ['] context-new catch 10 answer!
  lf-context @ ['] context-use catch nip 11 answer!
  2 slot@ -77 ['] lf-env-unpublish catch nip nip 12 answer!
  2 slot@ ['] lf-env-guarded catch nip 13 answer!  lf-owner @ 14 answer! ;
\ The undo words (M1, the review's probe p1): on the open slot 2, the
\ final slot 1 and the pool's mark.
: try-undo ( -- )
  2 slot@ ['] lf-env-undo catch nip 15 answer!
  1 slot@ ['] lf-env-undo catch nip 16 answer!
  lf-diag-clear outcome-ok 2 slot@ ['] lf-env-unfinished catch nip nip 17 answer!
  lf-diag-code@ 18 answer!  outcome-ok 1 slot@ ['] lf-env-ended catch nip nip 19 answer!
  marked-ior 20 answer! ;
\ Claiming and releasing contexts (the round-4 review's M1; its probes p1
\ and p5): the check claims an idle context with its own token and
\ selects it, and releases a context that another job (token 7) owns.
\ The claim gives false, the selection and the release abort, and
\ nothing changes; the check catches each abort and carries on.
context-new throw constant victim
context-new throw constant held  7 held context-claim drop
: use-ior ( context -- ior ) ['] context-use context-catch dup if nip then ;
: try-contexts ( -- )
  context-check-owner victim context-claim 21 answer!  victim use-ior 22 answer!
  held ['] context-release catch dup if nip then 23 answer! ;
\ The parallel scheduler's entry (the fifth review's probe p7), with the
\ ior of a job that threw: refused before it records the THROW, so
\ nothing is recorded and the check's own context is not spent.
: try-job-entry ( -- )
  lf-diag-clear -5 2 lf-env-hand-over-job 25 answer! 24 answer!
  lf-env-spent? 26 answer!  lf-diag-code@ 27 answer! ;
: trying-check ( -- )
  me 2 = if try-public try-inside try-undo try-contexts try-job-entry then syn-check ;
8 fresh-env
' syn-check 2 checked-run
T{ ' trying-check 2 checked-step step-failures @ lf-env-spent? -> outcome-rejected 0 false }T
T{ 0 answer@ 1 answer@ 2 answer@ 3 answer@ 4 answer@ -> outcome-invalid true outcome-invalid true outcome-invalid }T
T{ 5 answer@ 6 answer@ 7 answer@ 8 answer@ -> 0 outcome-invalid outcome-invalid outcome-invalid }T
T{ 9 answer@ 10 answer@ 11 answer@ -> false -2 -2 }T
T{ 12 answer@ refused? 13 answer@ refused? 14 answer@ -> true true context-check-owner }T
T{ 15 answer@ refused? 16 answer@ refused? 17 answer@ refused? 18 answer@ -> true true true lf-diag-none }T
T{ 19 answer@ refused? 20 answer@ refused? -> true true }T
T{ lf-owner @ lf-context @ context-main = pool-count 3 slot@ lf-slot-final? -> 0 true 1 false }T
T{ 1 slot@ lf-slot-accepted? 1 deps 0 slot@ lf-slot-accepted? -> true 0 1 true }T
T{ 21 answer@ 22 answer@ 23 answer@ victim context-idle? held context-owner @ -> false -2 -2 true 7 }T
T{ 24 answer@ 25 answer@ 26 answer@ 27 answer@ -> outcome-invalid true false lf-diag-none }T
env-free
held context-release  held context-free throw  victim context-free throw
\ The review's probe p4: the check of 3 begins 2, claims it ok and hands
\ it over, then begins 3 again and claims ok. The inner hand-over is
\ refused, so 2 (C, which uses the unknown Z) is not published, and is
\ rejected when its own turn comes. (The claim for 3 is the check's own
\ verdict, which the publisher re-checks and accepts.)
: rogue ( -- )
  2 lf-env-begin drop outcome-ok lf-env-finish lf-env-hand-over 1 answer! 0 answer!
  3 lf-env-begin drop outcome-ok lf-env-finish ;
8 fresh-env
' syn-check 2 checked-run
T{ ' rogue 3 lf-env-step 0 answer@ 1 answer@ 2 slot@ lf-slot-final? -> outcome-ok false outcome-invalid true false }T
T{ ' syn-check 2 lf-env-step lf-input-rollback -> outcome-rejected false outcome-ok }T
env-free
\ A THROW that reaches the publisher's CATCH after the final mark (only an
\ asynchronous one, such as an interrupt, can) leaves the published slot
\ as it is, with its dependencies in the pool (L2).
8 fresh-env
' syn-check 1 checked-run
1 lf-env-begin drop syn-check
lf-env-pub-mark store-mark drop
T{ 1 slot@ lf-env-write -> outcome-ok }T
T{ 1 slot@ -28 lf-env-unpublish lf-input-rollback 1 slot@ lf-slot-final? 1 deps pool-count -> outcome-ok true 0 1 1 }T
env-free
\ A publication that returns without making its slot final (here a hook
\ moves the final mark elsewhere) is a fault: invalid, whatever outcome
\ it wrote, recorded with code 0, and undone like a THROW.
create elsewhere /lf-slot allot
: misdirect ( -- ) swap drop elsewhere swap ;
8 fresh-env
' syn-check 1 checked-run
' misdirect is lf-env-before-final
T{ ' syn-check 1 lf-env-step lf-diag@ nip -> outcome-invalid true 1 0 lf-diag-publisher-fault }T
' lf-env-no-fault is lf-env-before-final
T{ 1 slot@ lf-slot-final? 1 cleared? pool-count elsewhere lf-slot-final? -> false true 0 true }T
T{ ' syn-check 1 lf-env-step lf-input-rollback 1 deps pool-count -> outcome-ok false outcome-ok 0 1 1 }T
env-free

\ A THROW inside a check (G-P6): the declaration is invalid and the
\ context spent, and lf-env-run goes on in a new context from its maker,
\ which it frees at the end; the spent context refuses to begin another
\ check. Each run starts in a spare context holding the main input, so
\ that the main context stays usable for the tests below.
: throwing-check ( -- ) me 1 = if -78 throw then syn-check ;
create check-contexts decls cells allot
variable makes
: counting-maker ( -- context ior ) 1 makes +! main-maker ;
: noting-check ( -- ) lf-context @ me cells check-contexts + ! throwing-check ;
: checked-in ( i -- context ) cells check-contexts + @ ;
: spare ( -- context ) main-maker throw dup context-use ;
: unspare ( context -- ) context-main context-use context-free throw ;
spare constant spare-1
8 fresh-env 0 makes !
T{ ' noting-check ' counting-maker lf-env-run makes @ lf-context @ spare-1 = -> outcome-ok 1 true }T
T{ 0 checked-in spare-1 = 1 checked-in spare-1 = 2 checked-in spare-1 <> -> true true true }T
T{ 26 checked-in 2 checked-in = 2 checked-in context-main <> -> true true }T
lf-env-view drop
T{ 1 lf-env-outcome 8 lf-env-outcome 23 lf-env-outcome 26 lf-env-outcome -> outcome-invalid outcome-unknown outcome-unknown outcome-ok }T
env-free 8 fresh-env
T{ lf-env-spent? 0 lf-env-begin lf-diag@ nip -> true outcome-invalid 0 0 lf-diag-publisher-fault }T
spare-1 unspare env-free 8 fresh-env
T{ lf-env-spent? 0 lf-env-begin -> false outcome-ok }T
env-free
\ The step records the THROW and spends the context.
spare constant spare-2
8 fresh-env
' syn-check 1 checked-run
T{ ' throwing-check 1 lf-env-step lf-diag@ nip lf-env-spent? -> outcome-invalid false 1 -78 lf-diag-publisher-fault true }T
env-free spare-2 unspare
\ So does an abort the check does not catch, such as context-release's
\ inside a check (M1), here on the check's own context.
: releasing ( -- ) lf-context @ context-release syn-check ;
spare constant spare-8
8 fresh-env
' syn-check 1 checked-run
T{ ' releasing 1 lf-env-step lf-diag@ nip lf-env-spent? -> outcome-invalid false 1 -2 lf-diag-publisher-fault true }T
env-free spare-8 unspare
\ A maker that fails, throws or gives the current context stops the run
\ after the THROW, with slot 1 invalid and slot 2 not final; the run's
\ caller is current again.
: no-maker ( -- context ior ) 0 -1 ;
: throwing-maker ( -- context ior ) -80 throw ;
: same-maker ( -- context ior ) lf-context @ 0 ;
: maker-trial ( maker -- outcome slot1 final2? back? )
  spare >r 8 fresh-env ['] throwing-check swap lf-env-run lf-env-view drop
  1 lf-env-outcome 2 slot@ lf-slot-final? lf-context @ r@ = env-free r> unspare ;
T{ ' no-maker maker-trial -> outcome-invalid outcome-invalid false true }T
T{ ' throwing-maker maker-trial -> outcome-invalid outcome-invalid false true }T
T{ ' same-maker maker-trial -> outcome-invalid outcome-invalid false true }T
\ The run adopts only a context that is idle, neither the main nor the
\ current one, and not spent, and checks that before it frees anything
\ (ADR 0012, Amendment 1): a maker giving anything else stops it.
\ Something that is not a context, the main context (here not spent,
\ the run started in a spare one) and a context a job owns:
: junk-maker ( -- context ior ) pad 0 ;
: main-giver ( -- context ior ) context-main 0 ;
context-new throw constant owned
7 owned context-claim drop
: owned-maker ( -- context ior ) owned 0 ;
T{ ' junk-maker maker-trial -> outcome-invalid outcome-invalid false true }T
T{ lf-env-spent? ' main-giver maker-trial lf-context @ context-main = -> false outcome-invalid outcome-invalid false true true }T
T{ ' owned-maker maker-trial owned context? owned context-idle? -> outcome-invalid outcome-invalid false true true false }T
\ The same rules clause by clause (white-box), from a spare context that
\ is not spent: only a context that is idle, neither the main nor the
\ current one, and not spent may be adopted.
: spend-in ( context -- ) lf-context @ swap context-use lf-env-spend context-use ;
main-maker throw constant fresh-one
spare constant here-now
T{ fresh-one lf-env-fresh? here-now lf-env-fresh? context-main lf-env-fresh? -> true false false }T
T{ owned lf-env-fresh? pad lf-env-fresh? 0 lf-env-fresh? -> false false false }T
fresh-one spend-in
T{ fresh-one lf-env-fresh? lf-context @ here-now = -> false true }T
here-now unspare fresh-one context-free throw
owned context-release owned context-free throw
\ ... and the caller's own context, at the second replacement (spent by
\ then, as the run leaves it only after a THROW in it): the run stops,
\ and the caller's context stays, current again.
variable caller  variable calls
: caller-maker ( -- context ior )
  1 calls +! calls @ 1 = if main-maker else caller @ 0 then ;
: twice-throwing ( -- ) me 1 = me 2 = or if -78 throw then syn-check ;
spare caller ! 0 calls ! 8 fresh-env
T{ ' twice-throwing ' caller-maker lf-env-run calls @ -> outcome-invalid 2 }T
T{ caller @ context? lf-context @ caller @ = -> true true }T
env-free caller @ unspare
\ A maker must leave exactly its two cells: one that leaves one or three
\ counts as one that threw, and the run stops with the stack as it was.
: one-cell-maker ( -- x ) 0 ;
: three-cell-maker ( -- x y z ) 1 2 3 ;
T{ ' one-cell-maker maker-trial -> outcome-invalid outcome-invalid false true }T
T{ ' three-cell-maker maker-trial -> outcome-invalid outcome-invalid false true }T
\ A maker that leaves the context it made selected: the run restores the
\ current context (context-catch) before it tests the answer, and goes on.
: selecting-maker ( -- context ior ) main-maker over context-use ;
T{ ' selecting-maker maker-trial -> outcome-ok outcome-invalid true true }T
\ A maker that gives an address that cannot be read (here true, a flag
\ given by mistake) stops the run like any other refused answer (L1): no
\ THROW reaches the caller, whose context is current again, and at the
\ second replacement the context the run made before is freed.
: flag-maker ( -- context ior ) true 0 ;
variable flag-calls
: late-flag-maker ( -- context ior )
  1 flag-calls +! flag-calls @ 1 = if main-maker else flag-maker then ;
: run-caught ( check maker -- outcome ior ) ['] lf-env-run catch dup if >r 2drop -1 r> then ;
variable home-7
\ (The spare context's lookup list gets its heap block first: it is the
\ context's, freed with it, not the run's.)
: from-spare ( -- ) spare home-7 ! 8 fresh-env 8 lf-cand-looks slab-hold drop ;
: back-home? ( -- flag ) lf-context @ home-7 @ = ;
from-spare live-blocks @ constant blocks-7
T{ ' throwing-check ' flag-maker run-caught back-home? -> outcome-invalid 0 true }T
T{ live-blocks @ blocks-7 - 2 slot@ lf-slot-final? -> 0 false }T
env-free home-7 @ unspare
from-spare 0 flag-calls ! live-blocks @ constant blocks-8
T{ ' twice-throwing ' late-flag-maker run-caught back-home? -> outcome-invalid 0 true }T
T{ live-blocks @ blocks-8 - flag-calls @ 3 slot@ lf-slot-final? -> 0 2 false }T
lf-env-view drop
T{ 1 lf-env-outcome 2 lf-env-outcome -> outcome-invalid outcome-invalid }T
env-free home-7 @ unspare
\ The run frees the contexts it made, never one a maker gave that it
\ refused (L5): the second replacement is a spent context the caller
\ made; the run stops, frees the context it adopted at the first, and
\ leaves the refused one alone.
main-maker throw constant given  given spend-in
variable given-calls
: giving-maker ( -- context ior )
  1 given-calls +! given-calls @ 1 = if main-maker else given 0 then ;
from-spare 0 given-calls ! live-blocks @ constant blocks-10
T{ ' twice-throwing ' giving-maker lf-env-run back-home? given-calls @ -> outcome-invalid true 2 }T
T{ live-blocks @ blocks-10 - given context? given context-idle? -> 0 true true }T
env-free home-7 @ unspare  given context-free throw
\ A maker that leaves another owner token selected (the fifth review's
\ probe p9a): the run restores the caller's token, as it restores the
\ current context, and goes on. (The token is reset before the results
\ are compared, so that a failure here cannot break the tests below.)
: token-maker ( -- context ior ) main-maker 7 lf-owner ! ;
: token-reset ( -- token ) lf-owner @ 0 lf-owner ! ;
from-spare
T{ ' throwing-check ' token-maker run-caught token-reset back-home? -> outcome-ok 0 0 true }T
lf-env-view drop
T{ 1 lf-env-outcome 2 lf-env-outcome -> outcome-invalid outcome-rejected }T
env-free home-7 @ unspare
\ A check cannot claim the run's home context (M1, the review's probe
\ p2): after the check of 1 threw there, the run goes on in a context
\ from its maker, where the check of 2 tries. The claim gives false, and
\ the run ends normally, back in its home context, which stays idle.
variable home-claim
: home-claiming ( -- )
  me 1 = if -78 throw then
  me 2 = if context-check-owner home-7 @ context-claim home-claim ! then syn-check ;
from-spare
T{ ' home-claiming ' main-maker run-caught back-home? home-claim @ -> outcome-ok 0 true false }T
T{ home-7 @ context-idle? -> true }T
env-free home-7 @ unspare
\ The maker is trusted harness code, but it must leave the current
\ environment as it found it (L2): one that makes another current stops
\ the run at once, before any check runs there, and the context it gave
\ is freed; the slots published before stay, the others are not final.
: finals ( -- n ) 0 lf-env lf-env-length 0 ?do i slot@ lf-slot-final? 1 and + loop ;
from-spare lf-env constant env-start
8 lf-env-new drop constant env-other
: switching-maker ( -- context ior ) env-other lf-env-use drop main-maker ;
live-blocks @ constant blocks-9
T{ ' throwing-check ' switching-maker lf-env-run lf-env env-other = finals -> outcome-invalid true 0 }T
T{ live-blocks @ blocks-9 - back-home? -> 0 true }T
env-start lf-env-use drop
T{ finals lf-env-view drop 1 lf-env-outcome -> 2 outcome-invalid }T
env-free home-7 @ unspare
\ The run answers ok only when, at its end, the environment it started in
\ is still current and every slot is final. A check that stores into a
\ slot (as a stray write might: no guard sees a plain store) makes it
\ invalid; so does one that makes another environment current by a plain
\ store and begins its declaration there, even when that environment then
\ has every slot final (here all but 26 were checked there beforehand).
: unfinalising ( -- ) syn-check me 26 = if 0 0 slot@ lf-slot-state ! then ;
: moving ( -- )
  me 26 = if env-other lf-envs lf-envs-current ! 26 lf-env-begin drop then syn-check ;
from-spare
T{ ' unfinalising ' main-maker lf-env-run finals -> outcome-invalid 26 }T
env-free home-7 @ unspare
from-spare lf-env constant env-moved
env-other lf-env-use drop ' syn-check 26 checked-run env-moved lf-env-use drop
T{ ' moving ' main-maker lf-env-run lf-env env-other = finals -> outcome-invalid true 27 }T
T{ main-count verdicts-match? -> true }T
env-moved lf-env-use drop
T{ finals -> 26 }T
env-free home-7 @ unspare
\ ... and so does a last slot that is open at the run's end (L3): the
\ check of 26, the last, throws, and the maker that replaces its context
\ clears the slot's final mark, as a stray write might.
: last-throwing ( -- ) me 26 = if -78 throw then syn-check ;
: last-opening ( -- context ior ) 0 26 slot@ lf-slot-state ! main-maker ;
from-spare
T{ ' last-throwing ' last-opening lf-env-run finals 26 slot@ lf-slot-final? -> outcome-invalid 26 false }T
env-free home-7 @ unspare
T{ env-other lf-env-free -> outcome-ok }T
\ The run frees every context it made (G-P6): a check throwing at 1, 2
\ and 3 makes three, and none is left once the run ends.
: thrice-throwing ( -- ) me 1 4 within if -78 throw then syn-check ;
spare constant spare-3
\ (Room for every lookup, so that the environment's pools do not grow.)
1024 fresh-env 8 lf-cand-looks slab-hold drop 0 makes ! live-blocks @ constant blocks-then
T{ ' thrice-throwing ' counting-maker lf-env-run makes @ live-blocks @ blocks-then - -> outcome-ok 3 0 }T
lf-env-view drop
T{ lf-context @ spare-3 = 1 lf-env-outcome 3 lf-env-outcome 4 lf-env-outcome -> true outcome-invalid outcome-invalid outcome-unknown }T
env-free spare-3 unspare
\ A check with a wrong stack effect (M2): the stack depth and the cell
\ below the check, a copy of its declaration's number, are checked when
\ it returns. A change makes the declaration invalid, recorded with
\ lf-env-unbalanced, and spends the context; the run goes on in a new
\ one and leaves the caller's stack as it was.
: leaky ( -- ) syn-check me 3 = if me then ;
: overwriting ( -- ) syn-check me 3 = if drop 99 then ;
: eating ( -- ) syn-check me 3 = if drop then ;
: unbalanced-trial ( check -- outcome makes slot3 slot4 same-depth? )
  spare >r 8 fresh-env 0 makes ! depth >r ['] counting-maker lf-env-run
  depth r> = >r makes @ lf-env-view drop 3 lf-env-outcome 4 lf-env-outcome
  r> env-free r> unspare ;
T{ ' leaky unbalanced-trial -> outcome-ok 1 outcome-invalid outcome-unknown true }T
T{ ' overwriting unbalanced-trial -> outcome-ok 1 outcome-invalid outcome-unknown true }T
T{ ' eating unbalanced-trial -> outcome-ok 1 outcome-invalid outcome-unknown true }T
spare constant spare-4
8 fresh-env
' syn-check 3 checked-run
T{ ' leaky 3 lf-env-step lf-diag@ nip lf-env-spent? -> outcome-invalid false 3 lf-env-unbalanced lf-diag-publisher-fault true }T
env-free spare-4 unspare
\ The run's check and maker wait on the return stack while a check runs
\ (S4): at 1 this check replaces the cell two below its frame with another
\ maker, at 2 it throws, and the run's own maker makes the new context.
\ The cell it replaced is the run's caller's (here a 0): as below a job's
\ word, nothing protects those.
variable spoofed  0 spoofed !
: spoof-maker ( -- context ior ) true spoofed ! main-maker ;
: spoofing-check ( -- )
  me 1 = if >r drop ['] spoof-maker r> then me 2 = if -78 throw then syn-check ;
spare constant spare-5
8 fresh-env 0 makes !
T{ 0 ' spoofing-check ' counting-maker lf-env-run nip spoofed @ makes @ -> outcome-ok false 1 }T
env-free spare-5 unspare
\ The task's context and token come back after a check, whatever it did
\ to them, as after a job's word: this check selects the main context by
\ writing lf-context itself (context-use would refuse it).
: wanderer ( -- ) syn-check me 1 = if context-main lf-context ! then ;
spare constant spare-6
8 fresh-env
T{ ' wanderer ' main-maker lf-env-run lf-context @ spare-6 = lf-owner @ -> outcome-ok true 0 }T
T{ main-count verdicts-match? -> true }T
env-free spare-6 unspare
\ The fingerprint covers the input stores' identities and generations, so
\ it records how the input was loaded, not only what it holds (ADR 0012,
\ Amendment 1, item 4): a context that loaded the input twice cannot be
\ continued by a maker that loads it once. The run stops at the first
\ check in the new context, which is freed.
spare constant twice-loaded
main-input
1024 fresh-env 8 lf-cand-looks slab-hold drop 0 makes ! live-blocks @ constant blocks-twice
T{ ' throwing-check ' counting-maker lf-env-run makes @ live-blocks @ blocks-twice - -> outcome-invalid 1 0 }T
lf-env-view drop
T{ 1 lf-env-outcome 2 slot@ lf-slot-final? lf-context @ twice-loaded = -> outcome-invalid false true }T
env-free twice-loaded unspare
\ A check that never finishes is invalid.
: silent-check ( -- ) ;
8 fresh-env
T{ ' silent-check main-count checked-run step-failures @ -> 0 }T
T{ 0 lf-env-outcome 1 lf-env-outcome -> outcome-invalid outcome-invalid }T
env-free
\ No fixed limit on a check's dependencies (plan task 6.2.0): 17, more
\ than the old 16, are recorded, kept ascending, and the pool grows for
\ them. Input: 16 definitions, one using four, then one more.
: wide-input-1 ( -- )
  n.A def add n.B def add n.C def add n.D def add n.E def add n.F def add
  n.G def add n.H def add n.I def add n.J def add n.K def add n.L def add ;
: wide-input ( -- )
  lf-input-reset wide-input-1 n.M def add n.N def add n.P def add n.Q def add
  n.R def n.A uses n.B uses n.C uses n.D uses add n.S def add ends ;
wide-input
8 fresh-env
' syn-check 17 checked-run
: depend-all ( n -- outcome ) outcome-ok swap 0 ?do drop i lf-env-depend loop ;
T{ 17 lf-env-begin 16 depend-all lf-cand-count@ -> outcome-ok outcome-ok 16 }T
T{ 16 lf-env-depend lf-cand-count@ 3 lf-env-depend lf-cand-count@ -> outcome-ok 17 outcome-ok 17 }T
: ascending? ( -- flag ) true lf-cand-count@ 0 ?do i lf-cand-dep @ i = and loop ;
T{ ascending? -> true }T
\ Seventeen dependencies need room for seventeen in the pool, which holds
\ eight, four of them used: before it marks the pool, the publisher
\ replaces it by a block with room for 21, the four copied, the old block
\ linked from it.
outcome-ok lf-env-finish
lf-env lf-envh-pool @ constant first-block
T{ lf-env-hand-over lf-env-view 17 lf-env-outcome pool-count -> outcome-ok false outcome-ok outcome-ok 21 }T
T{ pool store-capacity @ lf-env lf-envh-pool @ @ first-block = -> 21 true }T
: deps-from ( first n -- flag ) true swap 0 ?do over i + dep i = and loop nip ;
T{ 17 slot@ lf-slot-deps @ 17 slot@ lf-slot-count @ 4 17 deps-from -> 4 17 true }T
T{ 0 dep 1 dep 2 dep 3 dep -> 0 1 2 3 }T
env-free
\ The list grows, and so does the place found by halving: in any order,
\ each dependency is recorded once, the list ascending.
wide-input
8 fresh-env
' syn-check 17 checked-run
: depend-down ( n -- outcome ) outcome-ok swap 0 ?do drop 16 i - lf-env-depend loop ;
: depend-odd ( -- outcome ) outcome-ok 17 1 ?do drop i lf-env-depend 2 +loop ;
T{ 17 lf-env-begin depend-odd 17 depend-down lf-cand-count@ ascending? -> outcome-ok outcome-ok outcome-ok 17 true }T
T{ 5 lf-env-depend 16 lf-env-depend 0 lf-env-depend lf-cand-count@ -> outcome-ok outcome-ok outcome-ok 17 }T
outcome-ok lf-env-finish
T{ lf-env-hand-over lf-env-view 17 lf-env-outcome -> outcome-ok false outcome-ok outcome-ok }T
env-free

\ ---------------------------------------------------------------------------
\ Row 7: axiom sets and provenance. Every accepted record of the main
\ input has the empty set, computed: "axioms: none".
main-input
8 fresh-env
' syn-check main-count checked-run
: axioms-none? ( -- flag )
  true main-count 0 ?do i expected@ ok? if i lf-env-axioms outcome-ok = swap 0= and and then loop ;
lf-env-view drop
T{ axioms-none? 2 lf-env-axioms 3 lf-env-axioms -> true 0 outcome-invalid 0 outcome-invalid }T
\ An axiom row for a declaration the snapshot cannot read (lf-axd-made,
\ chained by cleanup-families-3): none, row 0, and ok.
T{ 100000 lf-axd-made -> 0 outcome-ok }T
env-free
\ With a test-only allowlist bit on a synthetic record, the union reaches
\ every user, directly or not; without it in the allowlist, every user is
\ still accepted, as Lean accepts it (owner decision 4 as amended), its
\ set holding the bit that makes it NOT PROVED (lf-env-unproved).
: rest ( -- ) main-count 1 ?do ['] syn-check i checked-step drop loop lf-env-view drop ;
: axiom-trial ( allowed -- )
  8 fresh-env lf-env lf-envh-allowed ! ['] syn-check 1 checked-run 1 0 slot@ lf-slot-axioms ! rest ;
1 axiom-trial
T{ 1 lf-env-axioms 8 lf-env-axioms 23 lf-env-axioms 26 lf-env-axioms -> 1 outcome-ok 1 outcome-ok 1 outcome-ok 0 outcome-ok }T
T{ 0 lf-env-axioms 11 lf-env-axioms -> 1 outcome-ok 0 outcome-ok }T
\ The axiom table's rows (lf-env-axiom-deps; review of cleanup-families-3,
\ M2): the main input has no axiom, so every slot's row is the empty one,
\ row 0, shared, and the table holds one row (lf-axd-row-for keeps a row
\ only when no equal one is there); a shared row r is r and ok.
: axd-rows# ( -- n ) lf-axd-rows slab-count lf-axd-width@ / ;
T{ 26 ' drop lf-env-axiom-deps axd-rows# -> outcome-ok 1 }T
T{ 5 lf-axd-row-for 0 lf-axd-row-for -> 5 outcome-ok 0 outcome-ok }T
\ No room for slot j's row: the rows slab filled to its capacity and its
\ growth refused (heap-watch.fs) give -1 and full, the cells under the
\ call kept.
: rows-filled ( -- ) lf-axd-rows dup slab-capacity over slab-count - swap slab-claim 2drop ;
: axd-refused ( j -- r outcome ) rows-filled 1 heap-refusals ! lf-axd-made 0 heap-refusals ! ;
T{ 55 8 axd-refused lf-axd-rows dup slab-count swap slab-capacity =
   -> 55 -1 outcome-full true }T
\ Whether a quotient name's holder is not final (lf-env-quot-open?; review
\ of cleanup-families-3, L1): with no room in the name store for one of the
\ four names (Quot.lift, made first here), its holders cannot be looked up,
\ which counts as not final; with room, no slot of this input holds Quot.mk.
: quot-mk ( -- name ) s" Quot.mk" lf-stmt-intern 0= abort" quot-mk" ;
: names-crowded ( -- limit ) lf-name-capacity lf-name-count @ lf-name-capacity! drop ;
: quot-open-crowded? ( name i -- flag )
  names-crowded >r lf-env-quot-open? r> lf-name-capacity! drop ;
T{ quot-mk 5 quot-open-crowded? quot-mk 5 lf-env-quot-open? -> true false }T
env-free
0 axiom-trial
T{ 1 lf-env-outcome 8 lf-env-outcome 23 lf-env-outcome 11 lf-env-outcome 26 lf-env-outcome -> outcome-ok outcome-ok outcome-ok outcome-ok outcome-ok }T
T{ 1 lf-env-axioms drop lf-env-unproved 11 lf-env-axioms drop lf-env-unproved -> 1 0 }T
T{ 1 lf-env-unlisted? 11 lf-env-unlisted? 999 lf-env-unlisted? -> true false true }T   \ bits that cannot be read: unlisted
env-free
\ A check that drops a dependency's bit is caught by the publisher.
: lossy-check ( -- ) syn-check 0 lf-env-cand lf-cand-axioms ! ;
8 fresh-env 1 lf-env lf-envh-allowed !
' syn-check 1 checked-run
1 0 slot@ lf-slot-axioms !
T{ ' lossy-check 1 checked-step ' lossy-check 2 checked-step -> outcome-invalid outcome-rejected }T
env-free
\ Provenance: a record marked "not re-checked" labels its users in a
\ development run, and is a fault in a final run.
: provenance-trial ( mode -- )
  8 fresh-env lf-env lf-envh-mode ! ['] syn-check 1 checked-run
  lf-provenance-saved 0 slot@ lf-slot-provenance ! rest ;
: provenance ( d -- p ) slot@ lf-slot-provenance @ ;
lf-mode-development provenance-trial
T{ 1 lf-env-outcome 1 provenance 23 provenance 11 provenance -> outcome-ok 1 1 0 }T
env-free
lf-mode-final provenance-trial
T{ 1 lf-env-outcome 11 lf-env-outcome 11 provenance -> outcome-invalid outcome-ok 0 }T
env-free
\ The snapshot's loader (plan step SN3, kernel/env-snapshot.fs) fills a
\ candidate marked saved (lf-env-saved!): in a development run it is
\ published saved and its users, directly or not, rest on it
\ (lf-env-origin: snapshot, uses-snapshot, checked); in a final run the
\ publisher refuses it (invalid).
: saved-check ( -- ) me 0= if lf-env-saved! then syn-check ;
: origin-trial ( mode -- )
  8 fresh-env lf-env lf-envh-mode ! ['] saved-check main-count checked-run lf-env-view drop ;
: origins ( -- o0 o1 o23 o11 )
  0 lf-env-origin 1 lf-env-origin 23 lf-env-origin 11 lf-env-origin ;
lf-mode-development origin-trial
T{ origins 0 lf-env-outcome -> lf-origin-saved lf-origin-uses lf-origin-uses lf-origin-checked outcome-ok }T
env-free
lf-mode-final origin-trial
T{ 0 lf-env-outcome 11 lf-env-origin -> outcome-invalid lf-origin-checked }T
env-free
T{ step-failures @ -> 0 }T

\ ---------------------------------------------------------------------------
\ The publisher's re-check catches checks that claim ok wrongly. Its five
\ parts are a table; the count follows the table, and the moved snapshot
\ is the part after the last.
T{ lf-rechecks# lf-recheck-moved -> 6 7 }T
: run-from ( to from -- ) ?do ['] syn-check i checked-step drop loop ;
8 fresh-env
3 0 run-from
\ An unknown outcome is never published as ok.
3 lf-env-begin drop outcome-unknown lf-env-finish
T{ lf-env-hand-over lf-env-view 3 lf-env-outcome 3 lf-env-handle -> outcome-unknown false outcome-ok outcome-unknown 0 -1 outcome-invalid }T
\ A duplicate of an accepted name claimed ok (N2 skipped).
7 4 run-from
7 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-recheck lf-env-hand-over lf-env-view 7 lf-env-outcome -> 4 true outcome-invalid false outcome-ok outcome-invalid }T
\ A dependency that is not accepted, or out of order, or a corrupted count.
8 lf-env-begin drop 1 lf-env-depend drop 3 0 lf-cand-dep ! outcome-ok lf-env-finish
T{ lf-env-hand-over -> outcome-invalid false }T
9 lf-env-begin drop 0 lf-env-depend drop 1 lf-env-depend drop
1 0 lf-cand-dep ! 0 1 lf-cand-dep ! outcome-ok lf-env-finish
T{ lf-env-hand-over -> outcome-invalid false }T
10 lf-env-begin drop lf-cand-deps slab-capacity 1+ lf-env-cand lf-cand-count !
outcome-ok lf-env-finish
T{ 0 lf-env-depend lf-env-hand-over -> outcome-invalid outcome-invalid false }T
\ An axiom set that differs from the union of the dependencies'.
11 lf-env-begin drop 1 lf-env-cand lf-cand-axioms ! outcome-ok lf-env-finish
T{ lf-recheck lf-env-hand-over -> 2 true outcome-invalid false }T
\ An ok claim after an undecided or an unsupported earlier declaration of
\ its name: lf-env-own-name says unknown or unsupported (K5), and the
\ publisher refuses it; the name keeps resolving to nothing accepted.
12 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-env-hand-over lf-diag@ nip -> outcome-invalid false 12 4 lf-diag-recheck }T
20 13 run-from
20 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-env-hand-over lf-diag@ nip -> outcome-invalid false 20 4 lf-diag-recheck }T
lf-env-view drop
T{ 12 lf-env-outcome 12 lf-env-handle nip nip n.D lf-env-lookup -> outcome-invalid outcome-invalid -1 outcome-unknown }T
\ F: slot 5 unsupported, slot 20 invalid (undecided): unknown first.
T{ 20 lf-env-outcome n.F lf-env-lookup -> outcome-invalid -1 outcome-unknown }T
T{ lf-input-rollback -> outcome-ok }T
env-free
\ A check that begins another declaration is a fault: its candidate is
\ not published, the run stops, and both slots can still be checked.
8 fresh-env
' syn-check 1 checked-run
: hijack ( -- ) 1 lf-env-begin drop syn-check ;
T{ ' hijack 2 lf-env-step lf-diag@ nip -> outcome-invalid true 2 lf-recheck-moved lf-diag-recheck }T
T{ 1 slot@ lf-slot-final? 2 slot@ lf-slot-final? scratch-gone? -> false false true }T
T{ ' syn-check 1 lf-env-step ' syn-check 2 lf-env-step -> outcome-ok false outcome-rejected false }T
env-free
\ L3 and scope: a repeated parameter, an axiom and an unsafe definition
\ claimed ok are faults; the check sees the first with lf-env-own-params.
lf-input-reset
n.A def n.u param n.u param add
n.B lf-kind-axiom decl no-value add
n.C def lf-safety-unsafe buf lf-idecl-safety ! add
n.D def add
ends
8 fresh-env
0 lf-env-begin drop
T{ lf-env-own-params n.u lf-env-param? -> outcome-rejected outcome-ok }T
outcome-ok lf-env-finish
T{ lf-env-hand-over -> outcome-invalid false }T
1 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-env-hand-over -> outcome-invalid false }T
2 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-env-hand-over -> outcome-invalid false }T
\ The candidate's outcome is sanitised: a value outside the vocabulary is
\ invalid.
3 lf-env-begin drop 99 lf-env-cand lf-cand-outcome !
T{ lf-env-hand-over lf-env-view 3 lf-env-outcome -> outcome-invalid false outcome-ok outcome-invalid }T
\ A skip (lf-env-skip, plan task 5.2.7) needs a check's snapshot: in a
\ view it is invalid and claims nothing.
T{ lf-kind-definition lf-safety-unsafe 1 lf-env-skip lf-env-cand lf-cand-skipped @
   -> outcome-invalid 0 }T
env-free
\ A skipped slot's name stays taken: N2 rejects a later declaration of it,
\ and the publisher refuses one claimed ok (part 4).
lf-input-reset
n.A def lf-safety-unsafe buf lf-idecl-safety ! add
n.A def add
ends
8 fresh-env
0 lf-env-begin drop true lf-env-skipped! outcome-rejected lf-env-finish
T{ lf-env-hand-over lf-env-view drop 0 lf-env-skipped? -> outcome-rejected false true }T
1 lf-env-begin drop
T{ lf-env-own-name lf-diag-code@ -> outcome-rejected lf-diag-already-declared }T
1 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-env-hand-over lf-diag@ nip -> outcome-invalid false 1 4 lf-diag-recheck }T
env-free

\ ---------------------------------------------------------------------------
\ Corruption fails closed: a slot state that is not final, two accepted
\ slots of one name, a damaged environment header or pool, a changed input.
main-input
8 fresh-env
' syn-check main-count checked-run
lf-env-view drop
T{ 1 slot@ lf-slot-state @ -> lf-state-final }T
2 1 slot@ lf-slot-state !
T{ n.B lf-env-lookup 1 lf-env-outcome 1 lf-env-handle nip nip -> -1 outcome-invalid outcome-invalid outcome-invalid }T
lf-state-final 1 slot@ lf-slot-state !
T{ n.B lf-env-lookup -> 1 outcome-ok }T
outcome-ok 7 slot@ lf-slot-outcome !
T{ n.A lf-env-lookup -> -1 outcome-invalid }T
outcome-rejected 7 slot@ lf-slot-outcome !
99 lf-env lf-envh-length !
T{ n.A lf-env-lookup 0 lf-env-outcome -> -1 outcome-invalid outcome-invalid }T
main-count lf-env lf-envh-length !
pool-count constant pool-now
pool store-capacity @ 1+ pool store-count !
T{ 0 lf-env-outcome n.A lf-env-lookup -> outcome-invalid -1 outcome-invalid }T
pool-now pool store-count !
T{ 0 lf-env-outcome n.A lf-env-lookup -> outcome-ok 0 outcome-ok }T
lf-term-count @ 1- lf-term-count !
T{ 0 lf-env-outcome n.A lf-env-lookup -> outcome-invalid -1 outcome-invalid }T
lf-term-count @ 1+ lf-term-count !
T{ 0 lf-env-outcome -> outcome-ok }T
\ A new input: the old environment is bound to the old one.
main-input
T{ 0 lf-env-outcome n.A lf-env-lookup lf-env-view -> outcome-invalid -1 outcome-invalid outcome-invalid }T
env-free

\ ---------------------------------------------------------------------------
\ Diagnostics (docs/programming/DIAGNOSTICS.md): each failure records its
\ code and numbers in the context's record; the first one wins, and
\ lf-env-begin clears it. The verdicts above are the same with recording.
: diag ( -- n1 n2 code ) lf-diag@ nip ;
8 fresh-env
' syn-check 7 checked-run
\ A step's diagnostic explains its declaration.
T{ ' syn-check 7 lf-env-step drop diag -> outcome-rejected n.A 0 lf-diag-already-declared }T
T{ ' syn-check 8 lf-env-step drop diag -> outcome-ok 0 0 lf-diag-none }T
T{ ' syn-check 9 lf-env-step drop diag -> outcome-rejected n.H 9 lf-diag-unknown-constant }T
T{ ' syn-check 14 lf-env-step drop diag -> outcome-invalid 13 14 lf-diag-too-early }T
: finish-run ( -- )
  main-count 0 ?do i slot@ lf-slot-final? 0= if ['] syn-check i checked-step drop then loop ;
finish-run
lf-env-view drop
lf-diag-clear
T{ n.D lf-env-lookup diag -> -1 outcome-unknown 3 outcome-unknown lf-diag-dependency-undecided }T
lf-diag-clear
T{ n.F lf-env-lookup diag -> -1 outcome-unsupported 5 0 lf-diag-dependency-unsupported }T
lf-diag-clear
T{ 999 lf-env-lookup diag -> -1 outcome-invalid 999 0 lf-diag-bad-argument }T
lf-diag-clear
T{ 0 0 lf-env-arity? diag -> outcome-rejected 0 1 lf-diag-level-count }T
lf-diag-clear
T{ 12345 0 lf-env-handle? diag -> outcome-invalid 12345 0 lf-diag-env-handle }T
lf-diag-clear
T{ 2 lf-env-depend diag -> outcome-invalid lf-env-serial @ 2 lf-diag-env-handle }T
\ The first failure wins.
T{ n.Z lf-env-lookup diag -> -1 outcome-rejected lf-env-serial @ 2 lf-diag-env-handle }T
T{ 999 lf-env-begin diag -> outcome-invalid 999 0 lf-diag-bad-argument }T
env-free
\ L2, then the publisher: a failed re-check, with its part (4: N2).
8 fresh-env
' syn-check 7 checked-run
11 lf-env-begin drop
T{ n.w lf-env-param? diag -> outcome-rejected n.w 0 lf-diag-undeclared-param }T
7 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-env-hand-over drop diag -> outcome-invalid 7 4 lf-diag-recheck }T
env-free
\ ... and when a slot of its name below it is not final yet (the check
\ started too early), even though none is accepted: an open slot never
\ reads as accepted, even one holding ok, as a slot being published does
\ before its final mark.
8 fresh-env
outcome-ok 0 slot@ lf-slot-outcome !
7 lf-env-begin drop outcome-ok lf-env-finish
T{ 0 slot@ lf-slot-accepted? 0 slot@ lf-slot-outcome @ -> false outcome-ok }T
T{ lf-env-hand-over drop diag -> outcome-invalid 7 4 lf-diag-recheck }T
env-free
\ ... even when that open slot already holds a rejected outcome, as a slot
\ being published does before its final mark.
8 fresh-env
outcome-rejected 0 slot@ lf-slot-outcome !
7 lf-env-begin drop outcome-ok lf-env-finish
T{ lf-env-hand-over drop diag 0 slot@ lf-slot-final? -> outcome-invalid 7 4 lf-diag-recheck false }T
env-free
\ G-P5's witness (plan task 7.3.1): a check that finds a slot below its
\ declaration not final notes it (lf-env-early?); a slot at or above it
\ does not, nor does a new check's beginning. A claim of ok that passes
\ every re-check from a check that noted one is still refused: part
\ lf-recheck-early, invalid.
8 fresh-env
7 lf-env-begin drop
T{ 7 slot@ lf-slot-final? lf-env-early? 3 slot@ lf-slot-final? lf-env-early? -> false false false true }T
T{ 7 lf-env-begin lf-env-early? -> outcome-ok false }T
env-free
8 fresh-env
' syn-check 8 checked-run
8 lf-env-begin drop syn-check true lf-env-cand lf-cand-early !
T{ lf-env-hand-over drop diag 8 slot@ lf-slot-final? -> outcome-invalid 8 lf-recheck-early lf-diag-recheck true }T
env-free
\ A pool with room for one grows when a publication needs more (plan task
\ 6.2.0): declaration 1's dependency fills it, and declaration 8's two
\ are published in a block with room for 16. Freeing the environment
\ frees both blocks.
live-blocks @ constant blocks-before-pool
1 fresh-env
' syn-check 8 checked-run
lf-env lf-envh-pool @ constant small-block
T{ pool-count pool store-capacity @ -> 1 1 }T
T{ ' syn-check 8 lf-env-step lf-env-view 8 lf-env-outcome -> outcome-ok false outcome-ok outcome-ok }T
T{ pool-count pool store-capacity @ lf-env lf-envh-pool @ @ small-block = -> 3 16 true }T
env-free
T{ live-blocks @ blocks-before-pool - -> 0 }T
\ No room in the pool: only when the heap refuses a larger block
\ (heap-watch.fs), or the pool's identities are spent (white-box):
\ dependencies needed and capacity, nothing grown or appended.
1 fresh-env
' syn-check 8 checked-run
1 heap-refusals !
T{ ' syn-check 8 lf-env-step drop diag -> outcome-full 3 1 lf-diag-pool-full }T
T{ heap-refusals @ pool-count lf-env lf-envh-pool @ @ -> 0 1 0 }T
env-free
1 fresh-env
' syn-check 8 checked-run
max-n 1- pool store-serial !
T{ ' syn-check 8 lf-env-step drop diag -> outcome-full 3 1 lf-diag-pool-full }T
T{ pool-count lf-env lf-envh-pool @ @ -> 1 0 }T
env-free
\ A THROW in the publisher (in a check: above, with G-P6).
8 fresh-env
' syn-check 1 checked-run
3 throw-at ! ' throw-hook is lf-env-before-final
T{ ' syn-check 3 lf-env-step diag -> outcome-invalid true 3 -77 lf-diag-publisher-fault }T
' lf-env-no-fault is lf-env-before-final
env-free
\ L3 and the candidate's own limit.
lf-input-reset n.A def n.u param n.u param add ends
8 fresh-env
T{ 0 lf-env-begin lf-env-own-params diag -> outcome-ok outcome-rejected 0 0 lf-diag-duplicate-param }T
env-free
\ A list the heap cannot grow is full: the list made empty again, then
\ sixteen recorded, its first room, and the heap refuses the next
\ (heap-watch.fs): sixteen recorded, room for sixteen.
wide-input
8 fresh-env
' syn-check 17 checked-run
: deps-reset ( -- )
  lf-cand-deps slab-free 1 cells dup slab-limit-max lf-cand-deps slab-init drop ;
deps-reset
17 lf-env-begin drop 16 depend-all drop 1 heap-refusals !
T{ 16 lf-env-depend diag -> outcome-full 16 16 lf-diag-deps-full }T
T{ heap-refusals @ 2 lf-env-depend lf-cand-count@ -> 0 outcome-ok 16 }T
env-free

\ ---------------------------------------------------------------------------
\ K5's tie-break (ADR 0012 E5, as amended): with an undecided and an
\ unsupported earlier declaration of a name, and none accepted, a user is
\ unknown, in either input order, by lookup and by N2; the first
\ undecided one is recorded. Claiming ok instead is refused (part 4).
: tie-input ( -- )
  lf-input-reset
  n.A lf-kind-axiom decl no-value outcome-unsupported audit add   \ 0 unsupported
  n.A def outcome-unknown audit add                              \ 1 unknown
  n.B def n.A uses add                                           \ 2 unknown (K5)
  n.C def outcome-unknown audit add                              \ 3 unknown
  n.C lf-kind-axiom decl no-value outcome-unsupported audit add  \ 4 unsupported
  n.D def n.C uses add                                           \ 5 unknown (K5)
  n.A def add n.C def add ends ;                                 \ 6, 7 unknown (N2)
tie-input
8 fresh-env
' syn-check 2 checked-run
T{ ' syn-check 2 checked-step lf-diag@ nip -> outcome-unknown 1 outcome-unknown lf-diag-dependency-undecided }T
' syn-check 3 checked-step drop ' syn-check 4 checked-step drop
T{ ' syn-check 5 checked-step lf-diag@ nip -> outcome-unknown 3 outcome-unknown lf-diag-dependency-undecided }T
T{ ' syn-check 6 checked-step ' syn-check 7 checked-step step-failures @ -> outcome-unknown outcome-unknown 0 }T
lf-env-view drop
T{ 0 lf-env-outcome 1 lf-env-outcome 2 lf-env-outcome -> outcome-unsupported outcome-unknown outcome-unknown }T
T{ 3 lf-env-outcome 4 lf-env-outcome -> outcome-unknown outcome-unsupported }T
T{ n.A lf-env-lookup n.C lf-env-lookup -> -1 outcome-unknown -1 outcome-unknown }T
env-free
8 fresh-env
' syn-check 6 checked-run
6 lf-env-begin drop
T{ lf-env-own-name -> outcome-unknown }T
outcome-ok lf-env-finish
T{ lf-recheck lf-env-hand-over -> 4 true outcome-invalid false }T
env-free
main-input

\ ---------------------------------------------------------------------------
\ Row 8: determinism. The same input checked twice, in two environments
\ and two ways, gives the same verdicts and the same digests.
8 fresh-env
T{ ' syn-check ' main-maker lf-env-run -> outcome-ok }T
env-digest constant run-1
T{ main-count verdicts-match? -> true }T
env-free
8 fresh-env
T{ ' syn-check main-count checked-run step-failures @ -> 0 }T
T{ env-digest run-1 = main-count verdicts-match? -> true true }T
\ A second run over a finished environment is refused.
T{ ' syn-check ' main-maker lf-env-run env-digest run-1 = -> outcome-invalid true }T
env-free
T{ ' syn-check ' main-maker lf-env-run -> outcome-invalid }T
T{ lf-env-spent? -> false }T

\ The k of an auxiliary recursor's name T.rec_k: 0 for a leading zero, for
\ more than 19 digits and for a number beyond one cell, never read modulo
\ 2^64 (review rvUNNI L1: rec_18446744073709551617 is no rec_1).
: aux-k ( c-addr u -- k ) 0 -rot lf-name-str drop lf-env-aux-k ;
T{ s" rec_1" aux-k s" rec_42" aux-k s" rec_01" aux-k -> 1 42 0 }T
T{ s" rec_2147483647" aux-k -> 2147483647 }T
T{ s" rec_18446744073709551617" aux-k s" rec_99999999999999999999" aux-k -> 0 0 }T
T{ s" rec_340282366920938463463374607431768211457" aux-k -> 0 }T
\ The digits are decimal whatever BASE is (review reuse-out L3): under
\ HEX, rec_26 is k = 26 (1A), never 26 hexadecimal.
hex  T{ s" rec_26" aux-k s" rec_10" aux-k -> 1A 0A }T  decimal

\ The identity serial: once spent, no environment can be made.
lf-env-serial @ constant serial-now
max-n lf-env-serial !
T{ 8 lf-env-new -> 0 outcome-full }T
serial-now lf-env-serial !
T{ step-failures @ -> 0 }T

\ Last, as it cannot be undone: a THROW in a check in the main context
\ spends it for the rest of the program (ADR 0012, Amendment 1). It begins
\ no further check, and it can never be freed and replaced.
8 fresh-env
' syn-check 1 checked-run
T{ ' throwing-check 1 lf-env-step lf-env-spent? 2 lf-env-begin -> outcome-invalid false true outcome-invalid }T
T{ context-main ' context-free catch nip lf-context @ context-main = -> -2 true }T
T{ ' syn-check ' main-maker lf-env-run lf-env-spent? -> outcome-invalid true }T
env-free
T{ depth -> 0 }T
bye
