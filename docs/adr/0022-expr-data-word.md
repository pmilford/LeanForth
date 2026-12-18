# ADR 0022: Lean's node data in the term's data word, and the kernel's no-metavariable rule

Approval status: accepted 2026-12-17, gate: kernel (a new refusal) and format (the snapshot's tier section), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Lean's data word and the no-metavariable rule (2026-12-17)"

The owner approved it on 2026-12-17 at 21:05 in these terms: "building the cached flags as
Lean's data-word layout, with the snapshot format going to version 2 and the kernel refusing
any declaration that mentions a metavariable, as Lean's kernel does". It amends
[ADR 0016](0016-compact-store.md) C1 (the data word) and
[ADR 0020](0020-checked-snapshot.md) (the tier's format version).

## Summary in plain words

Every term node keeps a few facts about the whole term below it, computed once when the
node is made: how deep it is, whether a free variable, a metavariable or a universe
parameter occurs in it, and which bound variables are loose. Lean keeps exactly these facts
in each expression (`Expr.Data`) and every pass reads them before it walks. LeanForth kept
most of them, but a node with a metavariable below it had none, so the front end walked
every such term in full and could not tell when a term held no metavariable at all.

This record puts Lean's layout in LeanForth's one 32-bit data word, defines it for every
node, builds it with one shared set of words for both term stores, moves the snapshot's
tier format to version 2 (a version-1 file is refused, never read), and adds Lean's own
kernel rule: a declaration whose type or value mentions a metavariable is rejected.

## Context

- The data word (ADR 0016 C1) was: bits 0-19 the loose range, bit 20 a universe parameter,
  bit 21 a free variable, bits 22-31 the depth capped at 1023, and "no data" (the range all
  ones) for a metavariable leaf and every node above one (core/terms.fs before this record).
  It was built twice, in terms.fs (`lf-data-pair`) and in compact-exprs.fs (`data-merge`,
  `>data`).
- Measured on Init's slowest omega helper (gforth-fast, 34.9 s; architect report of
  2026-12-17): 82.7% of the samples in the front end's DAG walks, of which instantiateMVars
  50.4% and mkLambdaFVars' metavariable test 20.9%: walks that Lean skips with
  `if !e.hasMVar then return e` (MetavarContext.lean 645-647, 1127).
- Readers made up for the missing data in several ways: `lf-meta-has-fvar?` (now core/terms.fs's `lf-term-has-fvar?`) answered false
  for a node without data (wrong when it holds a free variable), abstract and instantiate1
  walked such nodes, and the kernel's caches cached nothing for them (a hidden safety net
  for "kernel terms have no metavariables").

## Decision

**D1. Layout.** One 32-bit word, the upper half of Lean's 64-bit `Expr.Data`
(`lean_expr_mk_data`, src/kernel/expr.cpp 104-114 of the pinned Lean): bits 0-7
approxDepth, saturating at 255 (expr.cpp 106, 121); bit 8 hasFVar; bit 9 hasExprMVar;
bit 10 hasLevelMVar; bit 11 hasLevelParam; bits 12-31 looseBVarRange. The lower half,
Lean's hash, is not kept: LeanForth hashes a record from its fields (terms.fs,
compact-tier.fs), and a cached hash would grow both 16-byte records by a quarter.

**D2. One builder.** `src/core/expr-data.fs` holds the layout, its readers and the
builders of a leaf, a bound variable, a pair (application, binder, projection), a let and
a node one level deeper. The compact tier (compact-levels.fs, compact-exprs.fs) and the
term store (terms.fs, with constant-term-boundary.fs's leaves) both call it, so an input
node and an equal store node carry one word; their two copies are gone.

**D3. Data for every node.** As Lean's `Expr.data` (Lean/Expr.lean 473-513): a
metavariable has hasExprMVar; a Sort or a constant takes hasLevelMVar and hasLevelParam
from its levels (the level store's flag cell holds those two bits, Level.hasMVar and
Level.hasParam, Lean/Level.lean 120-124); a free variable hasFVar; a bound variable its
index plus one; a literal and a projection leaf nothing. "No data" (the range all ones,
every other bit 0) is kept only where Lean has no counterpart: a form LeanForth does not
support (core/unsupported-forms.fs), a concrete Sort (the first checker's leaf, invalid in
a symbolic term, ADR 0007), a level or reference not valid when the node is made, a range
of 2^20 - 1 or more, and every node above one. A flag means "occurs at all": an assigned
metavariable keeps its bit, as in Lean.

**D4. Snapshot format.** The tier section's version (`tier-version`,
import/snapshot-tier.fs) goes from 1 to 2. The loader already refuses another version as
unsupported and computes every record's data word again and compares it, so an old file
is refused, never misread. No translator is kept in the product (the owner, 2026-12-17: no
backward compatibility before an alpha release). The committed fixture sets
(tests/snapshots/v7-v9) were translated once by a test tool,
`tests/support/translate-tier-v2.py`, as their READMEs say (a fresh save of set v9's
exports gives the translated bytes but the information section); every local `.lfsn` is
written again with `bin/leanforth check --save-snapshot`.

**D5. The kernel's no-metavariable rule** (Lean's `check_no_metavar`,
src/kernel/environment.cpp 87-90, called through `check_no_metavar_no_fvar` 97-99 on a
constant's type, 130, and on a definition's, theorem's or opaque's value, 173, 183, 203,
217, 262; on inductive types and constructors, src/kernel/inductive.cpp 261, 468).
`check-declaration.fs`'s audit gains step M, after U1 and before U2 and V1, on the type
and then the value: a root whose data word names a metavariable, term or level, is
*rejected* with diagnostic 102 and the node (Lean throws
`declaration_has_metavars_exception`, `KernelException.declHasMVars`, a kernel error); an
inductive block's audit (inductive-block.fs) runs the same step on every member's type,
constructor type and recursor rule before its U2. The one test of a node is
core/constant-term-scope.fs's `lf-cts-no-mvar`. A root with a data word is read in one step;
a root without one cannot be judged from its word, so M walks it, each node once (the
marks of constant-term-boundary.fs), and rejects the first leaf whose word names a
metavariable (a hole beside an unsupported form is rejected, never unsupported). M charges
no fuel (`lf-walk-uncharged`): it only reads what the nodes keep, and the fuel a check
reports, saved in its snapshot, stays what U2, V1 and inference charge.
A quotient record is not judged by it: Lean's `add_quot` never reads the record's type
(quot.cpp), and LeanForth's audit of it only warns.

Before this record such a declaration was refused as *invalid* (the graph audit's
`walk-bad-tag`, V1); no export can hold a metavariable and the front end refuses a hole
before it hands a declaration over (front/handover.fs, error 74), so no verdict of any
export changes and the verdict version stays 9.

**D6. The kernel's other readers** read loose ranges, free variables and parameters
through the readers of D2; after step M no metavariable occurs in a term a check builds,
which is what kernel/caches.fs's soundness argument assumes ("Kernel terms have no
metavariables", type_checker.h 33-39): the assumption is now checked, not left to the
missing data.

## Consequences

- Every snapshot of format 1 is refused; local snapshots are written again.
- A declaration that mentions a metavariable is rejected (code 102), not invalid.
- The depth saturates at 255 (Lean's approxDepth); its readers (cli/convert-stored.fs's
  bound of 64, front/expr-remap.fs's leaf test) need no more.
- The front end can skip, as Lean does, every walk of a term that holds no metavariable
  (Lean/MetavarContext.lean 645, 1127; Closure.lean 139; HasAssignableMVar.lean 27).
  Slice A2 does: core/terms.fs answers each question of the word with one reader
  (`lf-term-word-free?` and `-has?`, `lf-term-mvar-free?`, `-expr-mvar-free?`,
  `-level-mvar-free?`, `-fvar-mvar-free?`, `lf-term-has-mvar?`, `-has-fvar?`,
  `-no-params?`, `lf-term-loose`), the
  transitional `lf-meta-data@` is gone, and instantiateMVars, elimMVarDeps' search, the
  closure's scan, hasAssignableMVar, the level-metavariable tests, abstract, instantiate1 and
  instantiateLevelParams skip what the word shows they need not visit, each image the one
  the full walk gave. One answer becomes Lean's: `lf-term-has-fvar?` (hasFVar) is true of a
  term with a free variable beside a metavariable (decide's zetaReduce test, contradiction's
  `!localDecl.type.hasFVar`, Contradiction.lean 200). `lf-meta-has-mvar?` (hasMVar) is one
  read too, and so counts a metavariable under a smart-unfolding annotation, as Lean's mdata
  has its child's flag (the walk it replaces took the annotation for a leaf); so do
  `lf-meta-mvar-free?` (!hasExprMVar) and the leaf test of hasMVar's walk over a term without
  a word, each leaf read by its own word (review of 2026-12-18, Low 1).

## Rejected alternatives

- **A 1-byte side column of metavariable bits** (the first design of 2026-12-17): a node's
  facts in two places, a third construction path beside the two builders, and the
  "no data above a metavariable" rule kept, with its workarounds. Technical debt; the owner
  asked for the design on its merits.
- **A lazy per-node memo**: one hash probe per question, the cost measured at 40% of the
  walks it would replace.
- **Level-metavariable leaves without data** (no new storage): one-sided, and it hides
  those nodes' range and free-variable facts.
- **Lean's 64-bit word with the hash**: a quarter more memory per record for a hash
  LeanForth computes from the fields; a separate decision if hash-consing's profile asks.
