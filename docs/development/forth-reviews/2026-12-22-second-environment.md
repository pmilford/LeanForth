# Forth review: a file that makes a second environment (tr-gaps-2)

Range: `415e81ae..09925a49` (89504029, e637fee9, 09925a49). Findings: **2 blocking (trust), 0 high, 0 medium, 5 low**.

Both blocking findings give status 0 on the real command for a theorem that is false in the finished file. Both are also in
415e81ae (run there, same answer), so this range did not bring them in. But both break the rule that this range rewrites
(`library-same?`) and that ADR 0024 R5 and ELAB.md state, so they belong in this merge.

Probes: `/tmp/claude-1000/s/332615979086/scratchpad/rj/envs/l/` (runner `../el.sh TREE FILE`, run in that folder);
trees beside it: `new` = 09925a49, `old` = 415e81ae, `fix` = 09925a49 with the two fixes below.

## Blocking

### B1. An import is looked up by the name inside the object found, not by the slot's name
`src/bridge/settled.fs:73-76` (`library-same?`, `same-in?`).

`own-asked` asks the final Environment for the slot's name and gets `final`. `library-same?` then takes `final info-name`
and asks for the library slot of *that* name. An Environment's map can hold another constant's ConstantInfo under a key; Lean's
kernel goes by the key. If that other constant has a library slot too, it is compared with itself, and is "the same".

`a.lean` (imports `C`: `def Claim : Prop := True`, `def Falsy : Prop := False`; `Hk`: the command `forge!`, which inserts
`Falsy`'s info in `constants.map₁` under the key `Claim`):

    theorem c : Claim := trivial
    def useF : Prop := Falsy        -- gives Falsy a library slot
    forge!

- `elab`: `c: accepted; axioms: none`, `useF: accepted`, refused 0, **status 0** (new and old).
- Pinned Lean on `a2.lean` (the same, then `addDeclCore` of `no : False := c`): "Lean's kernel took c as a proof of False".
- Without `useF` (`a3.lean`) it is refused rightly: `Falsy` has no library slot then.

Fix (in `fix`; `a.lean` then gives `c: not supported yet ... it uses 'Claim', which was another constant`, status 2):

    : slot-constant ( d -- cinfo | 0 )   \ by the slot's own name, never by what the file has there
      dup ks-library? if slot-lean-name dup ks-library-of swap dec else ks-owner then ;
    : same-in? ( d final -- flag )
      swap slot-constant ?dup if one-constant? else drop false then ;

`library-same?` goes. Tests to add: the double in `tests/cli/elab.fs` (two imports, the final map gives one under the other's
name), a case in `tests/elab/corpus.txt`, and a fault that looks up by `info-name` again.

### B2. What the kernel uses for a string literal is not among the constants a slot rests on
`src/bridge/settled.fs:102` (`settle-one`) through `ks-deps`, `src/bridge/session.fs:401`.

`ks-deps` gives the constants that the declaration names. Lean's kernel, and ours, also turns a literal `"a"` into
`String.ofList [Char.ofNat 97]` (`src/kernel/string-literals.fs`), whose constants nothing names. The closure knows this
(`lit-deps`); the settling does not. So "all the way down" is not reached.

`str.lean` (`W1`: `def weird (_ : Nat) : Char := ⟨233, by decide⟩`; `other N by V` replaces the value of the import `N`):

    theorem c : "a".toByteArray.size = 1 := rfl
    other Char.ofNat by weird

- `elab`: `c: accepted; axioms: none`, refused 0, **status 0** (new and old).
- Pinned Lean on `str3.lean`: after the same two lines its kernel takes `c2 : "a".toByteArray.size = 2` by `Eq.refl`, then
  `no : False` from `c` and `c2`; `'no' does not depend on any axioms`.

Fix (in `fix`; `str.lean` then gives `it uses 'Char.ofNat', which was another constant when it was elaborated`, status 2). The
kernel already records, for each slot, every name it looked up, so no rule about literals has to be written a second time:

    \ session.fs, beside ks-deps: xt on each slot that the kernel found by a name it asked for itself.
    : ks-looked ( i*x d xt -- j*x )
      swap lf-env lf-env-slot {: xt s :}
      s lf-slot-looked @ 0 ?do
        i s lf-slot-look nip lf-look-slot+1 ?dup if 1- xt execute then loop ;
    \ settled.fs
    : settle-one ( d -- )
      dup accepted-slot? 0= if drop exit then
      dup slot-asked  dup ['] from-use ks-deps  dup ['] from-use ks-looked  drop ;

A separate word, since `ks-deps` also counts the imports a declaration uses (`src/cli/elab.fs:281`). The implementer should check
whether `src/bridge/recheck.fs:290` and `:351` (`slot-use`, `over-twin`) need the looked-up slots as well: I did not.
Tests: this case in `corpus.txt`, a double with a literal, a fault that drops the `ks-looked` line.

With both fixes: `tests/cli/elab.fs`, `tests/bridge/session.fs`, `tests/bridge/recheck.fs` exit 0; the honest `s.lean` 10
accepted, status 0; `honest.lean` 64 accepted, refused 0, status 0. No full tier was run on them. They change a trust rule's
code, so they need their own review and the owner's look.

## Low

- **L1. Wrong advice in a `module` file.** `dm.lean`, `strm.lean`: when Lean code replaced an import after the declaration, the
  refusal says `the exported and the private part of 'Q' (module Dm) differ; rebuild the module`, status 4. The declaration is
  refused, which is right, but the module is fine and a rebuild cures nothing. When the finished file's object is not the one
  met in pass 1, say `changed-text` with status 2.
- **L2. "rejected" where the kernel judged another constant.** `b.lean`: `P := Q`, both imported and checked; the file replaces
  `Q` by `False`, then `theorem t2 : ¬P := id`. Pinned Lean accepts it; `elab` says `t2: rejected: declaration type mismatch`,
  status 1. `P` is the object met before, so the closure does not look at `Q` again. Safe, but BRIDGE.md's new sentence ("what it
  uses was met before it, so the two agree all the way down") is not true for a map changed by hand. Say so there, or make it a
  plan row.
- **L3. A false reason.** `o.lean`: the file's own, kernel-checked `Claim` with another constant put before it in `map₁` is
  listed as `Claim: not checked: Lean code put it into the environment without LeanForth's kernel`. Status 2 is right. For an
  inserted object say that the finished file has another constant of its name (`audited`, `src/cli/elab.fs:474`).
- **L4. Two test gaps.** (a) `base-known!` (`session.fs`) without its `cl-written?` test passes session, elab, add-decl and
  recheck tests: a constant of the base that was met and refused then counts as known. (b) `unit-each` cut to a unit's first
  array passes them too. For the comparison that is nearly harmless (the recursors pin the block), but `unit-known!` then leaves
  out types and constructors, and `settle` would refuse every file that uses an imported inductive type. No unit test settles
  over a block's library slots.
- **L5. Text to correct with B1 and B2.** `settled.fs:13` ("the constants an equal one names are asked about by their own slots"),
  BRIDGE.md "a slot rests on what the slots it uses rest on", ELAB.md "only when each of these is what the finished file has":
  add what the kernel uses unnamed.

## The three questions

1. *Accepted over a constant that differs.* Yes: B1 and B2. These held: an equal `P` over a replaced `Q` (`d.lean`, status 2); a
   block whose constructor alone differs (`k.lean`, status 2); renamed universe parameters (`idd`, refused; stricter than needed
   and documented); equal blocks, a nested type, `Quot` and `Quot.sound` of a second environment (`s.lean`, accepted, status 0);
   field names alone differing (`s2.lean`, accepted, right: binder names); the two attacks in `module` files (`am.lean`,
   `dm.lean`, `strm.lean`, refused); the file's own constant under another's info (`o.lean`, refused). Not run on the real command:
   an unsafe or partial twin, and a second environment without `Quot` or `Eq` (read only: flags are compared, `no-quot` refuses).
2. *A genuine rejection made status 2, or a false reason.* None found. A `module` file with a hidden import's name (`own.lean`)
   prints the same on old and new; there the import has no library slot in pass 1. A second `trivial` added by `addDecl` in an
   ordinary file still gives Lean's `constant has already been declared` and status 1 (`w.lean`): Lean's check comes before the
   kernel's run. In pass 2 `ks-clash` is off (no `ks-kenv`). After a real clash a wrong declaration also gets status 2, as
   ELAB.md says. `missing-noted` can answer 2 where Lean says "unknown constant" for a name whose refused declaration was taken
   back; its sentence is true then and the status was 2 already.
3. *The earlier audit.* It compares only counts, as before. By reading: an own map that lists one object under two keys and has
   another in `map₁` alone would balance. I found no false statement that can come of it: each object listed is still found under
   its own name, and `settle` asks every slot. `ks-clash` runs only on a refusal, so its walk over the slots costs an accepted
   declaration nothing.

## Forth style

`forth-metrics.py --words 10` on the six changed source files: 676 words, 61% of 1-2 lines, 38% of 3-5, none longer; no word without
a stack comment. One line over 90 characters in `session.fs`, not of this range. Factoring, names and stack use are good; no
finding. No new module-level state: `ks-known` is a field of the context record `ks`, made in `ks-made`, freed in `ks-close`.

## Reuse

Searched: `src/` for `ks-deps`, `lf-slot-look`, `same-theorem?`, `expr-eqv`, `info-name`, `find-index`, `array-first`;
`check-duplicates.py` (184 baseline groups, none new or grown) and `check-lib-callers.py` (every library used). `one-constant?`
replaces two copies in `settled.fs`; `missing-noted` uses `find-index`, `ks-clash` `array-first`, `ks-known` `lib/memo.fs`.
No duplication found. `ks-looked` above has no existing equal among `ks-deps`' neighbours.

## Tests, docs, fixtures

I read the diffs of the tests, `il_fixtures.py`, `init-fail.seed`, the clock test and `join.toml`. The made-up C name is replaced only
when it occurs exactly once, else an error; the clock test now has its two readings in order. No finding.

## Run and not run

Run: 24 `elab` runs of 15 files of mine on `new`, `old` and `fix` (one, `w.lean`, stopped at my 110 s limit and run again to its end;
two of `s.lean` before I had corrected errors of my own in it); pinned Lean on each except `a3.lean`, `d.lean`, `own.lean` and
`honest.lean`; on `fix`, `tests/cli/elab.fs`, `tests/bridge/session.fs`, `add-decl.fs`, `recheck.fs`, `tests/rt/io.fs` (exit 0;
`add-decl.fs` and `io.fs` with the fix of B1 alone; `add-decl.fs` ends by printing `INTERNAL PANIC: out of memory`
with exit 0: its last cases provoke that panic on purpose, `heap-throw-sweep`); ten planted faults of my own on `new`, 8 noticed (L4 has the other two).
Not run: the faults of `join.toml`, the corpora, `make` targets, Gforth 0.7.3, `tests/il`, the implementer's own cases, and the
changed test files on an unchanged `new` (the faults that were missed ran the first four there).
An AI review does not replace the owner's approval of a trust rule.

END OF REVIEW

## Re-check of 0fe7240c

Range: `09925a49..0fe7240c`. Findings: **1 blocking (trust), 0 high, 1 medium, 1 low**. B1, B2, L3 and L5 are closed. L4 is closed as to its
tests, but the change made for its part (a) is wrong (R2).

Trees in `/tmp/claude-1000/s/332615979086/scratchpad/rj/envs/`: `n2` = 0fe7240c, `fx2` = `n2` with the fixes of R1 and R2. Files in `l/`.

### R1 (blocking). The audit of the file's own map compares two counts, not what is counted
`src/cli/elab.fs:493-500` (`found+`, `finished+`, `?readable`). Older than this branch: 415e81ae gives the same answer. It corrects
my answer to question 3 above, where I had seen that the counts can balance and wrongly found it harmless.

`find?` looks at `map₁` first. Lean writes a module file from `map₂` alone (`mkModuleData`, `Environment.lean:1859-1884`,
`foldStage2`). A constant moved to `map₁` is found, but is not in the file that Lean writes. The count notices one too few. But a
theorem put into `map₂` a second time under any key makes up for it, and Lean's import takes two equal theorems as one.

`B4.lean` (`lose Claim twice c`: `Claim` goes from `map₂` to `map₁`, `c` is entered again under the key `zz`):

    def Claim : Prop := True
    theorem c : Claim := trivial
    lose Claim twice c

- `elab`: `Claim: accepted`, `c: accepted; axioms: none`, refused 0, **status 0** (n2 and 415e81ae). With a `module` header
  (`Bm.lean`) the same, status 0.
- Pinned Lean writes `B4.olean` without `Claim`. `useB4.lean`, which imports it: `def Claim : Prop := False`,
  `theorem no : False := c`; `'no' does not depend on any axioms`, exit 0. `useBm.lean`: the same.
- `B3.lean` puts a `Claim := False` into `map₂` in the same way: `c: accepted`, then `Claim: not checked`, status 2; pinned Lean
  proves `False` from the module file alone.

Fix (in `fx2`): an object met twice in the file's own map is not readable. Then equal counts mean equal sets.

      /memo +field el-met       \ those met in its own map, by address      (in /el)
    : once! ( cinfo -- )   \ one that the map holds twice hides that another is missing
      0 el el-met memo-claim ?room  dup @ if unreadable then  true swap ! ;
    : finished+ ( cinfo -- ) dup finished? if once!  1 el el-audited +! else drop then ;
    \ in ?readable, before own-each:
      el el-met memo-free  1 1 el el-met memo-init ?room

With it `B4`, `B3` and `Bhide` give status 5 and no accepted line; `tests/cli/elab.fs` exit 0; `s.lean` 10 and `honest.lean` 64
accepted, status 0. (Comparing a count of distinct objects alone is not enough: the existing test `twice` fails then.) `Bm.lean`
was not run with the fix. Tests to add: `B4` in the corpus with and without the header, a double with one constant missing and
another there twice, and a fault that drops `once!`. BRIDGE.md should say that a module file is written from the own map alone.

### R2 (medium). The reasoning for `base-known!` does not hold: `Quot` is known without a slot
`src/bridge/session.fs:250`. When the true base is refused, `opened-on` starts over with nothing held, but `base-body` then calls
`kenv-find` on `Quot` again to see whether it is there, and `kenv-has` holds what it finds. The small base is accepted and
`base-known!` makes that `Quot` known, though it has no slot. A probe on the test's `forged` Environment (true `Eq`, false `Quot.mk`),
two theorems that use `Quot`, one after the other:

    09925a49:  both: it uses the imported 'Quot', which LeanForth's kernel rejected               code 1
    0fe7240c:  the first so; the second: the kernel's step ended without a verdict: invalid       code 4

Nothing false is accepted: the kernel finds no slot. But the reason and the status are wrong, and `ks-library-of` breaks its promise
("the constant of a name that has a library slot"), on which `settled.fs` and `ks-clash` rest. Fix: put the test back (in `fx2`; the
probe then prints as before, `tests/bridge/session.fs` exit 0), and correct the comment:

    \ The base's constants: of those held, the ones written (base-body can have met a Quot it does not use).
    : base-known! ( -- )
      ks ks-held @ [: ( cinfo -- ) dup cl-written? if known! else drop then ;] array-each ;

Test and fault: after `forged ax-A`, `s" Quot" nm known?` is false; the fault takes `cl-written?` out. The new line about `Eq` in the `odd`
Environment does not notice it, since there `Eq` is refused before.

### R3 (low). `slot-use` in a file that declares `Char.ofNat` itself
`src/bridge/recheck.fs:290`, plan row 9.4.9zb. By reading only: in a `prelude` file with a `module` header (Lean's own `Init/Prelude.lean`
is one) a string literal's use of the file's own `Char.ofNat` is not noted, so pass 2 may not show that slot to the kernel. That would
be a false refusal, never a false acceptance. `ks-looked` beside `ks-deps` there would cure it. Keep it in the row, with that file as test.

### The questions

- **`over-twin`: right to leave alone.** A twin is a theorem. The names the kernel makes by itself are `Nat`, `Nat.zero`, `Nat.succ`,
  `Bool.true`, `Bool.false`, `String`, `String.ofList`, `Char`, `Char.ofNat`, `List.cons`, `List.nil`; besides, it asks for types,
  constructors and recursors. No theorem among them.
- **Anything else the kernel uses unnamed and unrecorded?** I found nothing. By reading: every query of another kernel module goes
  through a recorded word (`lf-env-lookup-pass`, `lf-env-find`, `lf-env-first`); the direct reads take a slot number that such a
  query gave; a list of lookups that finds no room makes the outcome full. Built-in `Nat` operations go by names that the
  term, or a definition it uses, contains, so they are dependencies. `Bool.true` and `Nat.succ` can be produced without a
  query, but `Bool` and `Nat` are then reached through a type, and a block's members count as one. Projections, structure eta
  and the K rule ask for the type by a recorded query.
  Run on the real command, all refused with the right name, status 2: `n1.lean` (the literal is inside an imported definition, the
  use inside an imported theorem), `n2.lean` (`2 + 2 = 4`, then another `Nat.add`), `n3.lean` (`Nat.beq 2 2 = Nat.beq 3 3` with
  `Bool.true` replaced; `Nat.rec` on the literal 5 with `Nat.succ` replaced).
- **Caches and sets.** `kss-set` asks each recorded lookup again in the new set and refuses another answer. I did not look for a
  cache kept from one declaration's check to the next; the implementer's case with a second theorem `d` of the same literal covers it.
- **`own-asked` misled by a key or an equal constant of another name?** Not found. `slot-constant` goes by the slot's name.
  A definition of equal value under another name is refused (`eq.lean`), since the `all` list holds the name. An axiom has no such
  list and would count as the same; its type is the same then, so I see no harm. What misleads is R1: not `find?`'s
  answer, but that the written file is not what `find?` sees.

### Style, reuse, run

Style: no finding (`forth-metrics` on the three files: no word over 5 lines, none without a stack comment). `ks-looked` repeats the
shape of `ks-deps`, two lines, over another pool: acceptable. `once!` uses `lib/memo.fs`; `check-duplicates.py` on `fx2`: none new.

Run: on `n2`, `elab` on 12 files (`a`, `str`, `n1`-`n3`, `eq`, `Bhide`, `Bhide2`, `B3`, `useB3`, `B4`, `Bm`), and `B4` on 415e81ae;
on the fixes `B3`, `B4`, `Bhide`, `s`, `str`, `a`, `honest`; `tests/cli/elab.fs` and `tests/bridge/session.fs` on `fx2`; two probes of the
base (`tests/bridge/probe-quot*.fs` in my copies); pinned Lean on the new files. Not run: the changed test files on `n2` itself, the faults of
`join.toml`, the corpora, `make` targets, 0.7.3, ad43ff3b (later than this range).

END OF RE-CHECK

## Second re-check

Range: `0fe7240c..19d7c40f` (ad43ff3b, 19d7c40f). Findings: **0 blocking, 0 high, 1 medium, 2 low**. R1 and R2 are closed (`once!`
as proposed; `cl-written?` is back with the test on `forged`; R3 stays in 9.4.9zb). The new rule stops `P1.lean`'s way. It does not stop a file that forges its header.

Trees in `/tmp/claude-1000/s/332615979086/scratchpad/rj/envs/`: `n3` = 19d7c40f, `n2` = 0fe7240c. Files in `h/`.

### S1 (medium). A forged header gets through, with and without `module`
`src/bridge/recheck.fs:180-210` (`header`, `paired`, `home`), `src/cli/elab.fs:611-613`. Not new: the rule before had no such question at all.

`imports-paired` compares the final header with itself: its modules, their data, its regions. All of them can be taken from one
second environment, and they then agree. What Lean writes into the module file is `header.imports`, and nobody compares that
with the modules. Each case gives **status 0** and `c: accepted; axioms: none`, and pinned Lean takes `theorem no : False := c` in a file that
imports the module it wrote (`C`: `Falsy := False`; `C2`: `Falsy := True`):

| File | What its command does |
| --- | --- |
| `F6.lean` | imports `C2`, proves `c : Falsy`, then writes `C` for `C2` in `header.imports`. Nothing else is touched |
| `F1.lean` | takes constants, header and `const2ModIdx` from an `importModules` of `C2`; `imports` still says `C` |
| `F3.lean` | the same, and names the second environment's module `C` in `header.modules` too |
| `F2.lean` | as `F1`, in a file with a `module` header (`M`, `M2`) |

So the trick is not special to plain files: pass 2 of a `module` file takes the real constants from the same forged header. By `F3`, comparing the names of
`imports` with those of `modules` is not enough. (`const2ModIdx` alone gives an attacker nothing I could find: whichever module it names, that
module must hold the constant.)

**The plain answer.** A file that forges its own header cannot be judged by its final environment. What the
imports are must come from somewhere the environment is not. ELAB.md already says so in general: `elab` guards "against mistakes ... not
against a file written to deceive it", and points to `check --olean`. That advice holds here: `F5.lean` is `F1` over `Init.Prelude` alone, and

    bin/leanforth check --olean F5 --lean-path lib     ->  2289 declarations: 2288 accepted, 1 rejected   (declared type mismatch, D1-D5)

This is why S1 is not blocking. By the same measure my B1, B2 and R1 were also only reachable by a file written to deceive. I called them
blocking because they broke a rule the documents state without a limit, and they were cheap to close.

**What to do in this merge:** words only. BRIDGE.md and ELAB.md now state the module rule without its limit. Add beside it, and in ADR 0024 R5:

> The modules are those that the finished environment's own header names. Lean code that forges the header (`header.imports`, or the
> whole header of a second environment) is not noticed; check the module file with `check --olean`.

**The smallest sound rule against environments, if the owner wants one (a plan row, with a design first):** the final header's
`imports`, `modules`, `regions` and `moduleData` are the very objects that Lean's import made before the first command ran. They do not
change in an honest file: Environment.lean's own comment calls `setMainModule` the only modifier of the header, and outside that file I
found it called only while the header is processed. The two passes would then rest on data the file's
commands did not choose. The open point is where Forth takes hold of that header, between the import and the first command; I did
not find a ready place. The first kernel add is too late, as a command can forge before it. Even this rule falls to code
that writes into memory, so the sentence in ELAB.md stays true whatever is built. My advice: write the limit down now, and do not add more
comparisons of the environment with itself.

### S2 (low). The guard that keeps memory alive in a `module` file has no test
`src/cli/elab.fs:612` (`?paired`: `el el-module @ if exit then`). Taking the line out leaves `tests/cli/elab.fs` at exit 0. It is more than a
short cut: `imports-paired` begins with `mp-start`, which begins with `mp-free`, and that frees the regions read for the modules Lean left out,
while pass 2's session still holds their constants. (By reading; I did not run a `module` file without the line.) Say so in the comment, and
plant the fault against a test that sees it, such as a hidden import's case of `tests/elab/modules.txt`:

    \ A file without the header: its imports beside what their modules hold. (Never after pass 2: mp-start lets
    \ go of the files that pass 2 read, and the session still holds constants of theirs.)

### S3 (low). The cost of looking a constant up in its module
`module-holds?` runs without an index, so `mp-find-in` walks the module's constants from the start for each library slot. On `honest.lean` (1,689
slots) `settle` takes 0.25 s, against 0.02 s without the question; pairing takes 1.5 ms. That is 0.14 ms a slot: nothing here, about 2 s for 15,000
slots. No change is needed now. If a plain file over Mathlib shows it, call `mp-index` once there are many slots.

### The questions

1. S1.
2. **Honest files.** None refused, all status 0 unless said:
   - `G1.lean`: imports `T2` and `T3`, which both use the equations of `T1`'s functions and store such constants, and the `module` file `M`; uses `f.eq_1`, `g.induct`,
     both theorems, an `example`: 7 accepted;
   - the same with `--compare G1.olean`: "the file's constants are all Lean's", equal 6. (`mp-file` finds the index started and adds its file to it.)
   - `H1.lean`, `prelude` with `import Init.Prelude` and a string literal: 3 accepted. `H2.lean`, `prelude` without any import: 6 accepted;
   - `H3.lean`, no `import` line, `Quot.sound` from the base: 2 accepted;
   - `H4.lean`, cut short by `IO.Process.exit`: status 2 with its report, as there is no final environment and no pairing;
   - `honest.lean`: 64 accepted, 54 more, as before.
   Two equal theorems of two modules: read (`held-as?`) and covered by the double. I did not confirm that `T2` and `T3` hold one of the same name.
3. **Lifetimes.** Sound, by reading. In a plain file nothing is read through `mp` before `?paired`, so `mp-start` frees nothing. What `mp-known` takes
   are data of the final Environment, which `el-final` holds and nothing releases before the process ends. `--compare` comes after `settle` and only
   adds a region. `recheck-free` closes the session before it frees the regions. The one danger is S2's.
4. **Style, reuse, tests.** `forth-metrics` on the five files: no word over 5 lines, none without a stack comment; no new module-level state (`el-met`,
   `st-foreign` are fields of context records). `check-duplicates.py`: none new or grown; `check-lib-callers.py`: no complaint. Reuse is good:
   `paired`, `home`, `mp-find-in`, `one-constant?`, `same-theorem?` serve as they are. No finding but S2.

### Run and not run

Run: `elab` on `n3` for `F1`-`F3`, `F6`, `G1` (also with `--compare`), `H1`-`H4`, `honest`; `G1` and `honest` on `n2` for the time (the same within the
noise of a shared machine); `honest` twice on a copy that prints the times of `settle`; `check --olean` on `F5`; pinned Lean on all but `honest`; four planted
faults of my own against `tests/cli/elab.fs`, three noticed (the fourth is S2). Not run: the suites, the corpora, `join.toml`'s faults, the changed test files on
their own (the unnoticed fault ran `tests/cli/elab.fs` to exit 0), 0.7.3, a plain file over Mathlib, `F6`'s trick in a `module` file.
The owner should see S1's limit in plain words when he confirms R5.

END OF SECOND RE-CHECK

## Last read

Range: `19d7c40f..9d1d7d84`, by reading only. No finding that stops the merge. ELAB.md, BRIDGE.md, ADR 0024 R5 and row 9.4.9zc state S1 and its limit rightly,
the comment and the fault answer S2, and the LOG rows give my counts and outcomes rightly (that R1 is "older than the join" I now confirmed by reading: 7eb00efd compares the
same two counts). Two small notes: BRIDGE.md's "`check --olean` ... does notice" and the row's "rejects such a module file" rest on one run, `F5` (a plain file); I did not run it on a forged
file with a `module` header. And row 9.4.9zc names the files `F1` to `F6`, which exist only in a scratch folder (`/tmp/claude-1000/s/332615979086/scratchpad/rj/envs/h/`): keep them, with `C`, `C2`, `M`, `M2`, `Hh`, `Hi`, `Hj`, `Hm`, `Cp`, `C2p`, before it is cleared.

END OF LAST READ
