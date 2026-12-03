# Done check: statement language, slices A and B (2026-12-02)

Independent done checker (Sonnet), on main 59e56a1c. Its report follows unchanged except for the scratch path.

**Coordinator's resolution (2026-12-02, 21:06):** verdict DONE on behaviour. Its two wording defects are fixed in the commit that adds this file: LANGUAGE_REFERENCE.md now says error 455 is reported at `end` and names the place, and that error 73 comes first when the variable is then applied; and that a `rfl` or anonymous-constructor proof that does not typecheck is answered 131 (not supported), not as invalid. Its caution on "566 written" is kept in the plan row: written, not checked; 94 are accepted.

---

DONE CHECK: statement language A+B
Verdict: DONE for the checked scope (works end to end), with two small wording defects below. Stage "done" also needs the plan row, CI and review records, which are outside this check. Everything ran under `ulimit -u 500` from the repo root with `bin/leanforth check --env tests/front/s2-slice.ndjson --elab-data tests/front/s2-slice.elab.ndjson FILE`, and Lean was the pinned binary (no elan proxy). Files are under (scratch)/done-ab/ (lf/*.lf, lean/all.lean, lean/w0*.lean, out-*.txt, simp.out).

Claim: A user can write theorem statements with universes and sorts read by position, and with binders inside terms, and `bin/leanforth check` hands them to the kernel with the type and value equal to pinned Lean's, universe parameter names and order included.
Syntax came only from LANGUAGE_REFERENCE.md (lines 156-186, 748-780, 859-1090). I wrote 21 files of my own. I compared LeanForth's type and value with Lean's node for node using tests/front/elab-dump.fs (`s2-dump`) against Lean's `sx` dump from tests/front/tactics/universes/universes.lean, with the universe parameter list included.

Accepted theorems (LF = LeanForth, exit 0 and "tNN: accepted; axioms: none" for each except t14; Lean = pinned Lean exit 0 on the twin file; "=" means node for node equal, type and value):
| id | LeanForth text, abbreviated | Lean twin | terms |
| t01 | `universe u universe v / u v max Sort implicit: α / α explicit: a / a a =` `:= rfl` | `.{u,v} {α : Sort (max u v)} (a : α) : a = a` | = |
| t02 | `u 1 + Sort implicit: α  u Type implicit: β` | `{α : Sort (u+1)} {β : Type u}` | = |
| t03 | `u v imax Sort implicit: α` | `Sort (imax u v)` | = |
| t04 | `_ Sort implicit: α  _ Type implicit: β` | `{α : Sort _} {β : Type _}`; types `.{u_1,u_2}` | = |
| t05 | `Prop` p q r, arrows `p q -> q r -> p r -> -> ->`, `by-intro:` x3 | `(p→q)→(q→r)→p→r` | = (type and value) |
| t06 | `Nat Nat Nat → → explicit: g`, `a 3 g` | `(g : Nat → Nat → Nat) (a)` | = |
| t07 | `∀` over `x`, `by-intro: x by-rfl` | `∀ x, x + k = x + k` | = |
| t08 | `x 2 + fun` equality of two `fun`s | `(fun x => x+2) = fun y => y+2` | = |
| t09 | `Nat explicit: x  x x + 6 =  ∃`, `:= << 3 rfl >>` | `∃ x, x+x=6 := ⟨3, rfl⟩` | = |
| t10 | `forall` goal proved by `by-intro: n by-rfl` | `∀ n, n+1 = n+1` | = |
| t11 | `u Sort implicit: α`, `α α -> explicit: f` applied | `{α : Sort u} (f : α → α) (a)` | = |
| t12 | `u Type`, `v Type`, `α β Prod` | `Prod α β`, `.{u,v}` | = |
| t13 | `universe u`, `u Sort`, `_ Sort`, `α β ->`, `' f ' f =` | `.{u} {β : Sort _}` gives `.{u,u_1}`, `Eq.{imax u u_1}` | = |
| t14 | `¬ ∨ ∧` with `by-sorry` | `by sorry` | type =; value differs only in the `sorry` term, as expected. LeanForth reports "NOT PROVED: depends on sorryAx" (exit 0), which is honest. |
That is 14 theorems and 28 type/value pairs, with 27 equal and 1 differing (the sorry value).

Wrong theorems (LF exit; Lean twin):
- w01 unused `universe u`: LF 4, error 75 "unused universe parameter". Lean refuses ("unused universe parameter 'u'").
- w02 `u explicit: x` (a level used as a term): LF 2, error 73 at `x`. With a statement of `True` (w10) it gives 4, error 455 "Unknown identifier `u`", reported at `end` with "see 3:3". w08 `u v max explicit: x` gives 4, 455. Lean refuses with "Unknown identifier u" under `autoImplicit false`. Under Lean's default autoImplicit the same text is accepted, but LeanForth has no auto-bound implicits (reference line 1090).
- w03 `2 Type implicit: α`: LF 4, error 18. Lean refuses ("Function expected 2"). The owner's decision of 2026-12-02 says LeanForth never reads `2 Type` as `Type 2`.
- w04 `n 1 + n =` proved by `rfl`: LF 2, error 131 "a coercion" (unsupported, not invalid). Lean refuses ("not definitionally equal"). w09, the same statement with `by-rfl`: LF 4, error 97 `rfl` failed. Lean refuses.
- w05 `Nat explicit: u  u Type explicit: α` (a variable hiding a universe name): LF 2, error 139 "a variable hides the universe parameter" (w05b with a valid `a = a` statement behaves the same). Lean ACCEPTS `(u : Nat) (α : Type u)`. So this is LeanForth's own refusal, documented at reference lines 903-912.
- w06 `∃ x, x+1 = x` with `<< 3 rfl >>`: LF 2, error 131. Lean refuses.
- w07 `v` undeclared inside `max`: LF 4, error 1 unknown name. Lean accepts (auto-bound universe `v`). This is LeanForth's own stricter refusal, documented at line 1090.
Every refusal failed closed (exit 2 or 4), and no wrong theorem was accepted.

Mistakes of mine, not defects (t05 mis-nested arrows and t13 `f f =` first gave exit 4, error 94 and error 3). I fixed the texts and reran them; both are accepted.

Harness: `make reference-simp-init JOBS=2 GFORTH=... LEAN=...` with INIT_EXPORT=.claude/work/IM/init.ndjson and INIT_SNAPSHOT=.claude/work/parallel-init/init-1.lfsn, exit 0. Output: "94 of 640 accepted with terms equal to pinned Lean's re-run node for node (L = 636 closed by Lean's re-run); 566 written, 74 cannot be written". Also "0 accepted with a statement LeanForth elaborates differently; 0 not accepted by the kernel; 0 accepted with a different term". The counts match 566 / 94 / 0. Of the 566 written statements, 395 are "not supported yet" (error 99) as proofs and 77 are refused with other codes (133, 120, 117, 121). So "writes 566 statements" is accurate, but a reader should not take it as 566 checked. The Makefile put `scripts/lean-cache.py` in as LEAN, so Lean's output may be replayed from the cache. I did not check whether it was.

Documentation defects:
1. docs/user/LANGUAGE_REFERENCE.md:890-892 says a level in a term's place is error 455 "at `u`". Observed: 455 is reported at `end` with "see line:col" pointing at the `u`, and when the variable is then applied (`x x =`) error 73 at `x` comes first. Wording should be: "error 455 at `end`, naming the place of `u`", plus a note about 73.
2. Lines 1085-1090 and 903-912 are accurate by my runs (139, 131 and the auto-bound refusals all met). The wrong-proof refusals for `n + 1 = n := rfl` and a wrong `∃` witness are error 131 "a coercion" (exit 2, "unsupported"), where Lean says "type mismatch". No document line says so. Suggest one sentence: "a `rfl`/anonymous-constructor proof that does not typecheck is refused as 131, not 4".
3. Line 158-159 says every form was written by an independent checker and accepted. My forms all worked, so no defect there.

Wording check: "LeanForth proves" was not used anywhere in what I read. Every theorem here is "checked by LeanForth's kernel from LeanForth text", and t14 is NOT PROVED (sorry). The statements are LeanForth text, the input form the claim names, and Lean only supplied the comparison dump.

Not part of the claim, met and failing closed: `2 Type` (error 18), the hidden universe name (139), `u v max` as a term (455).
