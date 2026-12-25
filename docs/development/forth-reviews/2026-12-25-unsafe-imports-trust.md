# Trust review of ADR 0027 as built

Commit range reviewed: `b1e882f9a..ca4217cb7` (branch tr-unsafe-build), and what came after it while I worked: `ca4217cb7..c7e17f14b`, read whole.
Findings: 0 critical, 0 high, 1 medium (M1), 3 low (L1 to L3). None is about trust.

## Verdict: CLEAN for trust, at c7e17f14b
I found no way to status 0 for a safe declaration that rests on an unsafe or partial constant, in default, `--all` (two orders, 1 and 2 jobs), `--separate` or `--trust-imports`.
M1 is a wrong word about a right file and a sentence of ELAB.md that is not so. The wrong status is older than this branch and only ever refuses; the sentence is this branch's; settle it with the merge (repair, or the sentence and a plan row).
An AI review does not replace the owner's yes to the exact change.

## Findings

### M1 (medium). A right file over an imported `unsafe inductive` is called rejected, status 1; ELAB.md says "not supported yet, status 2"
`docs/user/ELAB.md:8` and `:93` (both lines written by this change); cause in `src/bridge/add-decl.fs`, `found-exc` / `bar-exc`.

    -- MT.lean: unsafe inductive UI where | mk (n : Nat) : UI
    import MT
    unsafe def w : Nat → UI := UI.mk       -- pinned Lean: no message

    w: not supported yet by LeanForth: it uses the imported 'UI': unsafe inductive types are not supported yet
    w: rejected: invalid declaration, it uses unsafe declaration 'UI'          status 1

The second line is not the file's declaration. When Lean's `addDecl` fails it tries an axiom of the same name and type (`addAsAxiom`), a safe one, and the bar refuses that. The corpus case "imported unsafe inductive type" has the type only in a body, so it does not see this.
The same on df3e4306a, before this change (there for every imported marked type).
Repair, tried on a private copy of c7e17f14b: f1 gives 2, a really wrong import (f0) stays 1, a safe user stays 4; add-decl, unsafe-imports, recheck and cli/elab pass. It can only turn a 1 into another refusal.

    : own-undecided ( -- )   \ Lean's axiom in place of a declaration without a verdict has none either
      kd kd-decl @ decl-kind kind-axiom <> if exit then
      kd kd-name @ undecided-as 0= if exit then
      s" Lean's stand-in for a declaration that LeanForth has not checked" msg-new swap undecided! ;
    : stand-in-noted ( missing -- ) sorry-axiom? if own-undecided then ;
    ... in found-exc:  over swap bar-exc ?dup if own-undecided nip exit then given-exc ;

It does not mend a `match` on such a type (f4): Lean then puts an axiom of type `sorry` in the place of `w.match_1`, and `w` is refused over that, status 1. So correct the sentence in any case, for example "the declaration is told as not supported; the file ends with status 2, or 1 when Lean's code goes on with a stand-in for it", with a plan row for f4. A corpus case with the type in the signature is missing.

### L1 (low). An axiom or `sorry` reached only through a relaxed constant is named nowhere
c1: `public axiom cheat : False`, `unsafe def viaCheat : False := cheat` and a `sorry` in the import; the file's own `unsafe def w : False := viaCheat`. Status 0, `w: relaxed (unsafe); proves nothing`, no word of `cheat` or `sorryAx`; Lean's `#print axioms w` would name them.
The words "proves nothing" are true and enough for trust. One sentence in ELAB.md's row of `unsafe def`: "its axioms are not listed".

### L2 (low). With `--trust-imports`, an unsafe import whose body nobody read is not counted as believed
d0, d4: the import's `unsafe` definition has a wrong hidden body. By default the file ends with 1 (rejected); with the switch with 6, `w: relaxed (unsafe); proves nothing`, and "18 reached; 18 checked as the file sees them, 1 of them unsafe or partial ..., 0 believed, not checked".
ELAB.md:190 and :223 say that every definition which a module keeps to itself is believed, and that `believed` counts "the imported constants of which only the statement was used"; its own example counts the hidden safe `hid`. So the unsafe one is counted on the wrong side. Status 6 and the first line of the report still say that the hidden parts were not checked, and nothing accepted rests on it.
Repair: one sentence at :223 ("an `unsafe` or `partial` one with a hidden body is counted with those checked as the file sees them, as an unsafe axiom"), or count it as believed for the report alone (not in `hides-proof?`, where D1 needs it out).

### L3 (low). The owner summary's list of lines on the boundary lacks one
Point 4 names `taken-as` and `relaxed-only` (with `relaxed-run?`). `import-mark` (session.fs) puts the mark on the line that the kernel reads and belongs there too. Point 9 already tells its risk rightly. Add the name to point 4.

## 1. Is it the ADR and D1 to D7, and nothing more?
Yes. No kernel file changed. D1 came with tr-mark; D2 (`cl-withheld?` only with the closure's own reason; status 4 kept); D3 and D4 (a marked definition is a group of itself, a list with others is status 2); D5 (each entry of session.fs says who asks before it starts); D6 (counts and schema); D7 (tests and faults) are done.

Lines on the trust boundary. "Wrong" is what happens when the line fails; the last column says who catches it. File and word, at c7e17f14b:

| Where | What it says | When it is wrong | Second line |
|---|---|---|---|
| session.fs `relaxed-run?`, `relaxed-only`, `taken-as` | a rejected step with relaxed slots counts as checked | an unsafe import that was refused is told as checked; own unsafe code over it is "relaxed" | none, but the slot stays `rejected`: no theorem can use it |
| session.fs `unit-marked?` | which steps may be taken so | a safe import whose step ended relaxed is taken; then every safe user is refused by the kernel | `lf-slot-usable?` |
| session.fs `import-mark`, `simple-mark` | the mark on the line to the kernel | the constant is checked as safe. A definition must then pass the strict check; an axiom (`lcProof`) becomes an accepted axiom | `taken-as` (`left-out?` is asked again there: `ok` for a marked unit is invalid), then the axiom list: NOT PROVED |
| closure.fs `left-out?` (old, now also decides who asks) | what is unsafe or partial | both lines above fail together | the axiom list only |
| closure.fs `may-use?`, `held?`, `dump-asking`; session.fs `ks-need-for`, `ks-need`, `ks-dump`; add-decl.fs `mode-need`; recheck.fs `term-needs` | who asks | too strict: a right file is refused. Too loose: a marked slot is made that nobody safe should have asked for | kernel: `uses-unsafe`, `uses-partial` |
| session.fs `ks-need-names` (always "marked") | names from a hand-over | nothing: the kernel alone decides by design | kernel (fault `ui-kernel-look-up-handed`) |
| cli/elab.fs `reached-told`, `relaxed#` | the report's net and count | a wrong count; the net can only take a verdict away | - |

The owner summary's point 3 (no kernel line) is right: the diff has none. Point 4: see L3.

## 2. The attacks
Files in `/home/peter/code/LeanForth/.claude/work/unsafe/review/e2e/{m5,m3,m4}`, output in `review/log`. Run on ca4217cb7 unless said.

| Case | Pinned Lean | LeanForth |
|---|---|---|
| a1: own unsafe over `X`, unsafe in module MU; a2: theorem over `X`, safe in MS; `--all` a1 a2 a1 and a2 a1 a2, 2 jobs | accepts | 0, 0; the same in both orders, a2's theorems accepted over the safe one |
| b1 own unsafe over `lcProof`; b2, b3 theorem `False` over an import's forged safe theorem that names `lcProof`; `--all` b1 b3 b2 b1 (2 jobs), b2 b1 b3 (1 job) | accepts all (it believes imports) | b1 0; b2, b3 4, also after `lcProof` was checked relaxed for b1 in the library |
| d0/e0 wrong body, d4/e4 unsafe opaque over an unsafe one | believes | 1, "kernel rejected" |
| f0 import with an ill-typed type | rejects `w` | 1 |
| d2/e2 `all` list that names only another; d3/e3 list of two | believes | 0 relaxed; 2 |
| f2, f3 forged safe definition over a partial helper | believes | 4 |
| f1, f4 imported unsafe inductive | accepts | 1: M1 |
| g1 `implemented_by`, `extern`, `opaque` with one, `unsafe` term in a safe definition, `partial def` | accepts | 0; the unsafe halves relaxed, the safe ones never rest on them |
| h1 `Kernel.check`, `Kernel.isDefEq` and `addDeclCore` (questions over `ptrAddrUnsafe`, before and after, and the file's own `u`, `v`; adds over `v`, `lcProof` and an unsafe `t3`) | refuses t1, t2, t4 | the same refusals in the same words; `isDefEq` over own unsafe `u`, `v` is told as not supported; status 2 |
| h2, h3 theorems over `v`, `lcProof` added with `debug.skipKernelTC` | takes them unchecked | 1 |
| c1 axiom and `sorry` behind relaxed constants | accepts | 0 relaxed (L1) |

- `--all` of eight mixed files (2 jobs) and the same with `--separate`: each file as alone, 0 0 0 0 and 4 4 1 1.
- `--trust-imports`: a1, c1 0 (no `module` header; the report says the switch changes nothing), b3, f3 4, h3 1, d0, d2, d4 6.
- **F1 to F9** default and trust: unchanged (4; trust 4, F7 and F8 6 as before). **R0, R1, R3, R4, R7, R9, R9a** default, R0, R1, R9 trust, and an `--all` list of R0 R1 R7 R9 R9a R0: unchanged. F with `--all` and `--separate`, and R5, R3h: not run again.
- U1, U2, U3 (own unsafe over marked imports) went from 2 to 0 relaxed, trust 6, as intended; U4, T1, T3, A1 4 and C2 2, unchanged.
- On c7e17f14b: b1 0, b2 4, c1 0, d4 1, h3 1, f1 and f4 1; `Mathlib/Data/Quot.lean --compare`: status 0, 175 of 175 constants equal to Lean's, `Quot.unquot` relaxed, one import told as unsafe.

Only read: that the kernel's look-up is asked by every route (`lf-slot-usable?`, `lf-recheck-mode?`); the hand-over (`ks-need-names`) beyond the author's cases; the other five Mathlib files of the summary.

## 3. What the user reads
The relaxed imports are counted apart in the text and in JSON, and left out when there are none. ELAB.md's row about `unsafeCast` and `lcProof` is so. Too strong: ELAB.md:8 and :93 (M1). The summary is right but for L3.

## Tests and faults
unsafe-imports, closure, units, recheck, add-decl and cli/elab pass on both heads (Gforth 1.0.0). My five faults: any refusal of a relaxed slot counts as checked; a partial declaration asks as a safe one; the report's net not over library slots; partial ones not counted: caught. `term-needs` asks for a type as if its user were safe: not caught at ca4217cb7, caught at c7e17f14b.
Missing: the corpus case of M1.

## Forth style
`forth-metrics.py`, five files: 943 words, 62% of 1-2 lines, 37% of 3-5, none longer, none without a stack comment. No new global (one field, `cl-asking`, in the context record). `relaxed-run?` of the later commit is the right factoring. No style finding.

## Reuse
`check-duplicates.py`: no new group; `check-lib-callers.py`: clean. Looked for another "refused after undecided" word for M1: `stand-in-noted` is it, and the repair splits it rather than adding a copy. No general helper is new in the diff.

## Answers (branch tr-unsafe-build, 2026-12-25)

Texts only; no source changed.

- **M1:** ELAB.md says when the status is 1 instead of 2, and why. The repair, also for a `match` on such a type, and the missing corpus cases are part of plan 9.4.9zzb.
- **L1:** ELAB.md, the row of `unsafe def`: what a relaxed declaration rests on is not listed.
- **L2:** ELAB.md, `believed, not checked`: an `unsafe` or `partial` import with a hidden body is counted with those checked as the file sees them.
- **L3:** the owner's summary names `import-mark` too.
