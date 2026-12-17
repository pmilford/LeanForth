\ The declarations a natural LeanForth text makes, as the elaborator
\ (src/front/elab-decl.fs) builds them: for each, "NAME type SX" and
\ "NAME value SX", SX the S-expression of tests/front/s1-now.lean's
\ printer ((app F A), (lam T B), (pi T B), #i, Name.{levels}, Sort l, a
\ literal's value, a string literal's text in quotes as Lean's JSON
\ (none of the characters JSON escapes: statement slice C's reader takes
\ no backslash); (let T V B) and (let-nd T V B), batch-b.lean's; (proj S i E),
\ simp-2.lean's), so tests/front/check_elab.py compares them with pinned
\ Lean's node for node. The library and its elaboration data are the S1
\ slice's (run mode, as the command line binds them).
\ Usage: gforth tests/front/elab-dump.fs -e 's" FILE.lf" elab-dump bye'
require ../../src/load/checker.fs
require ../../src/load/front.fs
require ../../src/cli/check-lf.fs
decimal

\ The S1 slice by default; s2-dump uses S2's (tests/front/check_s2.py).
defer dump-lib ( -- c-addr u )
defer dump-data ( -- c-addr u )
:noname s" tests/front/s1-slice.ndjson" ; is dump-lib
:noname s" tests/front/s1-slice.elab.ndjson" ; is dump-data
: dump-must ( outcome -- ) ok? 0= abort" elab-dump: a loading step failed" ;
\ A name, its numeric parts as numbers (an arrow's a._@._internal._hyg.0).
: .part ( name -- ) dup lf-name-num? if lf-name-payload 0 .r else lf-name-text type then ;
: .nm ( name -- ) dup lf-name-prefix@ ?dup if recurse ." ." then .part ;
\ A level: its number when it is one; else a parameter's name, (succ L),
\ (max L M), (imax L M), ?l for a metavariable (statement slice A; the
\ Lean twins' pl prints the same).
: .lv-n ( level -- n level' )
  0 swap begin dup lf-level-tag@ lf-level-tag-succ = while lf-level-first@ swap 1+ swap repeat ;
: .lv-num? ( level -- n true | false )
  .lv-n lf-level-tag@ lf-level-tag-zero = dup 0= if nip then ;
defer .lv
: .lv-pair ( level c-addr u -- )
  ." (" type space dup lf-level-first@ .lv space lf-level-second@ .lv ." )" ;
: .lv-shape ( level -- )
  dup lf-level-tag@ case
    lf-level-tag-param of lf-level-first@ .nm endof
    lf-level-tag-succ of ." (succ " lf-level-first@ .lv ." )" endof
    lf-level-tag-max of s" max" .lv-pair endof  lf-level-tag-imax of s" imax" .lv-pair endof
    >r drop ." ?l" r> endcase ;
:noname ( level -- ) dup .lv-num? if nip 0 .r else .lv-shape then ; is .lv
\ A declaration's universe parameters, .{u,v} and a space, when it has any.
: .univs ( decl -- )
  lf-fdecl-universe-names dup 0= if 2drop exit then
  ." .{" 0 ?do i if ." ," then dup i cells + @ .nm loop drop ." } " ;
: .levels ( slot -- )
  lf-cref-pairs 0 ?do i if ." ," then dup i lf-cref-pair@ drop .lv loop drop ;
: .const ( t -- ) lf-term-first@ lf-cref-slot dup lf-cref-name@ drop .nm ." .{" .levels ." }" ;
defer .t
: .pair ( t c-addr u -- ) ." (" type space dup lf-term-first@ .t space lf-term-second@ .t ." )" ;
\ A lambda's or pi's binder: nothing, or with binders-dump its name and
\ kind as the presentation table holds them, NAME:K (K one of d i s c,
\ as tests/front/tactics/binders/binders.lean prints; ?:? for none).
defer .binder ( t -- )
' drop is .binder
: .kind ( kind -- ) s" disc" drop + c@ emit ;
: .named ( t -- ) lf-pres-binder@ if swap .nm ." :" .kind else ." ?:?" then space ;
: .bpair ( t c-addr u -- )
  ." (" type space dup .binder dup lf-term-first@ .t space lf-term-second@ .t ." )" ;
\ A let, LET (v, fun x : T => b), as Lean's letE x T v b: (let T v b),
\ (let-nd T v b) for a have (tests/front/tactics/batch-b/batch-b.lean).
: .let ( t c-addr u -- )
  ." (" type space dup lf-term-second@ dup lf-term-first@ .t space swap lf-term-first@ .t
  space lf-term-second@ .t ." )" ;
\ A projection e.i of the structure S, as Lean's proj S i e: (proj S i e).
: .proj ( t -- )
  ." (proj " dup lf-proj-leaf dup lf-proj-name .nm space lf-proj-idx 0 .r space
  lf-proj-struct .t ." )" ;
\ A literal's value in decimal, of any size, as Lean prints a Nat: a cell's
\ unsigned, a longer one's through a scratch arena (literals.fs's
\ lf-lit>big, bignum.fs's big>decimal; the Init omega replay's 2^63, 2^64).
: .lit-text ( leaf arena -- )
  tuck lf-lit>big abort" elab-dump: a literal" swap big>decimal abort" elab-dump: a literal"
  type ;
: .t-lit ( leaf -- )
  dup lf-lit-small? if lf-lit-cell 0 u.r exit then
  dup lf-lit-vector nip 8 * 64 + lf-lit-arena abort" elab-dump: no room"
  dup >r .lit-text r> lf-lit-arena-free ;
:noname ( t -- )
  dup lf-term-tag@ lf-tag-symbolic-sort = if ." Sort " lf-term-first@ .lv exit then
  dup lf-lit-leaf? if .t-lit exit then
  dup lf-str-leaf? if [char] " emit lf-str-text type [char] " emit exit then
  dup lf-term-tag@ case
    lf-tag-let of s" let" .let endof  lf-tag-let-nondep of s" let-nd" .let endof
    lf-tag-app of s" app" .pair endof  lf-tag-lam of s" lam" .bpair endof
    lf-tag-pi of s" pi" .bpair endof  lf-tag-bvar of ." #" lf-term-first@ 0 .r endof
    lf-tag-constant of .const endof  lf-tag-projection of .proj endof
    >r drop ." ??" r> endcase ; is .t
: .decl ( decl -- )
  dup lf-fdecl-name @ .nm ."  type " dup .univs dup lf-fdecl-type @ .t cr
  dup lf-fdecl-name @ .nm ."  value " lf-fdecl-value @ .t cr ;
: dump-own ( i -- ) dup lfa-library? if drop else lf-author-decl .decl then ;
: elab-dump ( c-addr u -- )
  dump-lib true lfc-library-open dump-must
  dump-data ck-stage ck-stage stage-manifest manifest-digest elab-read dump-must
  lfc-rooms dump-must lf-author-begin lf-author-file
  dup ok? 0= if ." stopped: " lf-author-error. cr drop exit then drop
  lf-author-count 0 ?do i dump-own loop ;
: s2-dump ( c-addr u -- )
  [: s" tests/front/s2-slice.ndjson" ;] is dump-lib
  [: s" tests/front/s2-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ S2's, each binder's name and kind printed (statement slice B,
\ tests/front/tactics/binders/check.py).
: binders-dump ( c-addr u -- ) ['] .named is .binder s2-dump ;
\ by-decide's slice (tests/front/tactics/decide/check.py; plan S3a).
: decide-dump ( c-addr u -- )
  [: s" tests/front/decide-slice.ndjson" ;] is dump-lib
  [: s" tests/front/decide-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ The same, each binder's name and kind printed (statement slice D,
\ tests/front/tactics/local-instances/check.py).
: local-instances-dump ( c-addr u -- ) ['] .named is .binder decide-dump ;
\ Simp's slice (tests/front/tactics/simp-1/check.py; plan row FE9).
: simp-dump ( c-addr u -- )
  [: s" tests/front/simp-slice.ndjson" ;] is dump-lib
  [: s" tests/front/simp-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ The equation slice and its format-4.2 data (tests/front/tactics/unfold/
\ check.py; simp family slice 2).
: eqns-dump ( c-addr u -- )
  [: s" tests/front/eqns-slice.ndjson" ;] is dump-lib
  [: s" tests/front/eqns-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ The case patterns' slice (tests/front/tactics/batch-h2/check.py; plan
\ row TB2, piece E).
: patterns-dump ( c-addr u -- )
  [: s" tests/front/patterns-slice.ndjson" ;] is dump-lib
  [: s" tests/front/patterns-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ The indexed families' slice (tests/front/tactics/prover-vec/check.py).
: vec-dump ( c-addr u -- )
  [: s" tests/front/vec-slice.ndjson" ;] is dump-lib
  [: s" tests/front/vec-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ omega's slice (tests/front/tactics/omega/check.py; batch O1).
: omega-dump ( c-addr u -- )
  [: s" tests/front/omega-slice.ndjson" ;] is dump-lib
  [: s" tests/front/omega-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ Prover batch B's slice: the equation slice's roots and rw's, split's
\ (tests/front/prover-b-slice.roots; tests/front/tactics/prover-b/check.py).
: prover-b-dump ( c-addr u -- )
  [: s" tests/front/prover-b-slice.ndjson" ;] is dump-lib
  [: s" tests/front/prover-b-slice.elab.ndjson" ;] is dump-data elab-dump ;
\ The command line's own check, after src/main.fs, each declaration of
\ the text printed as it is handed to the kernel (lf-front-closing runs
\ with the type and value below it; decide's check.py --init, against
\ Init's snapshot, plan S3a-ops); its exit code:
\   gforth-fast src/main.fs tests/front/elab-dump.fs -e "cli-dump (bye)" check ...
\ Only after src/main.fs, which has the command line. cli-dump-kinds
\ prints each pi's and lambda's binder kind in the type, (pi K T B), K
\ as .kind prints it, d for none, as the exporter reads it (lf-pres-
\ binder-name; the Init simp harness,
\ tests/front/check_simp_init.py: Lean's Expr == ignores binder kinds;
\ statement review B, M2, 2026-12-02).
[defined] cli-line [if]
variable dump-real
: .kind-only ( t -- ) lf-pres-binder-name nip .kind space ;
defer .typed ( t -- )
' .t is .typed
\ (.binder's own action back after, as action-of had it: re-check style note.)
: .t-kinds ( t -- ) action-of .binder swap ['] .kind-only is .binder .t is .binder ;
: dump-handed ( type value -- type value )
  lfa-this lf-fdecl-name @ dup .nm ."  type " lfa-this .univs 2 pick .typed cr
  .nm ."  value " dup .t cr ;
: dump-closing ( type value -- type value ) dump-real @ execute dump-handed ;
\ A helper theorem (front/aux-lemma.fs) as it is handed to the kernel,
\ before the theorem whose proof made it (the Init simp harness, simp
\ family slice 1).
: dump-aux ( decl -- )
  dup lf-fdecl-name @ .nm ."  type " dup .univs dup lf-fdecl-type @ .typed cr
  dup lf-fdecl-name @ .nm ."  value " lf-fdecl-value @ .t cr ;
: cli-dump ( -- code )
  action-of lf-front-closing dump-real ! ['] dump-closing is lf-front-closing
  ['] dump-aux is lf-front-aux-handed cli-line ;
: cli-dump-kinds ( -- code ) ['] .t-kinds is .typed cli-dump ;
[then]
