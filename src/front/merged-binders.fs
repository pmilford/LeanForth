\ The merged binders of format 4.3 (simp batch 8, task B2; docs/programming/
\ ELABORATION_DATA.md, "Format 4.3: the merged binders"): a kind added to
\ front/elab-data.fs's reader with elab-add-kind43, written by scripts/
\ export_simp.lean --merged-binders and checked by scripts/export_simp.py.
\ lean4export writes one node for expressions equal up to binder kinds
\ and names (Lean's BEq Expr, Expr.eqv; docs/design/S1_INTERFACE.md
\ section 4), so a binder front/lib-decode.fs decodes from the export is
\ marked as the export's, never read as the binder's own (binder-table.fs's
\ lf-pres-library-binder!; review of simp batch 7, M1). The generator
\ replays the export, its node numbers and codes checked by the finisher
\ against the export's, walks every expression the export wrote and lists
\ each lambda or Pi node that stands for expressions of more than one
\ binder kind. A node it walked and did not list stands for expressions of
\ its written kind alone: that kind is Lean's own.
\
\ merged_binders: exprs, the export's expression count; digest, the
\   FNV-1a digest (64 bits) of its nodes' codes in order, a code a node's
\   tag times 4 plus its binder kind (a natural number of any size; the
\   first record's is compared); complete, whether every binder the
\   generator walked had a node; nodes, the listed export expression
\   indices, ascending across the records, at most 4096 a record. Records
\   that disagree on exprs or complete, a node not above the one before
\   it or not below exprs, or, when the list is in force, a later
\   record's digest not the walk's or a node that is no lambda or Pi are
\   error 54; members are checked as elab-data.fs checks them (errors 10,
\   19, 22).
\
\ In force: when the first record is read, one walk of the stage's tier
\ (import/stage.fs's exprs-walk; a letE spans two numbers) counts its
\ records and folds their codes into a digest (lib/hash32.fs's
\ fnv64-step). The data's count and digest show that record k of the tier
\ is export node k, one record a node, on an export run and on a
\ snapshot run alike. Never on a 32-bit host, nor on a stage that
\ continued another's tier. A listed index then becomes its tier record
\ by a cursor that steps the records in number order.
\
\ The assumption (review of batch 10, I1): count and digest show that the
\ codes (tag and binder kind) are the export's in order, not that the
\ nodes are. That suffices because the data is bound to the export by
\ its SHA-256 (from a snapshot too), a stage that continued no tier fills
\ it in the export's order, one record a node (the export's Expr.eqv
\ merges more than the tier does), and tier-save and tier-load keep the
\ numbers. A reader that reordered the records (a parallel import, a
\ compaction) could swap nodes of equal codes and pass: it needs a
\ structural digest first. A listed binder then read as own is a
\ different term, which the kernel checks, never an unsound theorem.
\
\ lf-merged-own? ( e stage -- flag ): whether the binder kind of the tier
\ expression e of stage, a lambda or Pi, is Lean's own: data of format 4.3
\ read against stage, its records complete, the list in force, e one of
\ the records walked, and not listed. Else false: the export's kind,
\ marked as before (data older than 4.3, a list not complete, another
\ count or digest: a tier that held more or other records at the read,
\ an export that repeats an expression beside another record, a
\ continued stage; an expression the tier made after the read).
\
\ Example (tests/front/merged-binders.fs; tests/front/binder-merge.lean's
\ export, read but not sealed):
\   s" tests/front/binder-merge.elab.ndjson" lib digest elab-read .   \ 0
\   480 lib export>expr lib lf-merged-own? .   \ 0: BK.impl's and BK.expl's type
\
\ State: the context record mb (the read's counts, the walk's digest and
\ the cursor), the context slabs mb-records (the listed nodes' tier
\ expressions, ascending) and mb-units (one unit a record, unused);
\ emptied by every reset of the data (the kind's clear). Loads in decimal
\ whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/bits.fs
require ../lib/hash32.fs
require ../lib/decimal.fs
require ../import/stage.fs
require ./elab-data.fs
require ./eqn-data.fs   \ format 4.2's kinds first: elab-add-kind43 comes after them

begin-structure /mb
  field: mb-exprs    \ the records' expression count
  field: mb-whole    \ true: they say complete
  field: mb-image    \ true: the tier's records were the export's nodes (mb-image?)
  field: mb-last     \ the last node read, or -1
  field: mb-count    \ the walk's records
  field: mb-sum      \ the walk's digest
  field: mb-bound    \ the tier numbers it walked
  field: mb-k        \ the cursor: export node mb-k is tier record mb-t
  field: mb-t
end-structure
/mb context-record: mb
1 cells context-slab: mb-records   \ the listed nodes' tier expressions, ascending
1 cells context-slab: mb-units     \ the records' units (unused)
: mb-clear ( -- ) mb-records slab-clear mb-units slab-clear mb /mb erase -1 mb mb-last ! ;

\ ---- The record's steps ( value u -- outcome ), u its unit: 0 for the first.
: mb-unfit ( -- outcome ) elab-e-merged elab-refuse ;
: mb-fit ( flag -- outcome ) if outcome-ok else mb-unfit then ;
\ A head member: the first record's kept at addr, a later one's the same.
: mb-same ( x u addr -- outcome ) swap if @ = mb-fit else ! outcome-ok then ;
: mb-exprs! ( value u -- outcome )
  swap c" exprs" elab-member elab-u32
  ok-then? if swap mb mb-exprs mb-same else nip then ;
: mb-complete! ( value u -- outcome )
  swap c" complete" elab-member elab-bool
  ok-then? if swap mb mb-whole mb-same else nip then ;
: mb-exprs? ( n -- flag ) mb mb-exprs @ = ;
\ The walk: a tier tag's code (export_simp.lean's exprCode: the export's
\ tag times 4 plus a binder's kind; 44 for a tag no export node has),
\ written at load from core/compact-exprs.fs's named tags.
here tag-mdata 1+ cells allot constant mb-codes
: mb-code! ( code tag -- ) cells mb-codes + ! ;
: mb-kinds! ( code tag -- ) 4 0 do over i + over i + mb-code! loop 2drop ;
44 0 mb-code!  0 tag-bvar mb-code!  4 tag-sort mb-code!  8 tag-const mb-code!
12 tag-app mb-code!  16 tag-lam mb-kinds!  20 tag-pi mb-kinds!  36 tag-proj mb-code!
24 tag-let mb-code!  24 tag-let-nondep mb-code!  44 tag-let-body mb-code!
28 tag-nat mb-code!  32 tag-str mb-code!  40 tag-mdata mb-code!  44 tag-fvar mb-code!
: mb-code ( e stage -- c ) stage-tier expr-tag@ cells mb-codes + @ ;
: mb-mix ( e stage -- outcome )
  mb-code mb mb-sum tuck @ swap fnv64-step swap ! 1 mb mb-count +! outcome-ok ;
: mb-walk ( stage -- )
  0 mb mb-count ! fnv64-start mb mb-sum ! dup input-exprs mb mb-bound !
  ['] mb-mix exprs-walk drop ;
\ The tier's records, in number order, are the export's nodes, record k
\ node k: their count and digest the data's (the digest at index), on a
\ 64-bit host and a stage that continued no tier.
: mb-may? ( -- flag ) fnv64? elab-read-stage stage-continued @ 0= and ;
: mb-summed? ( index -- flag ) mb mb-sum @ u>decimal elab-natural= ;
: mb-image? ( index -- flag )
  mb-may? 0= if drop false exit then elab-read-stage mb-walk
  mb-summed? mb mb-count @ mb-exprs? and ;
\ A later record's digest, the list in force: the walk's (else 54).
: mb-later ( index -- outcome )
  mb mb-image @ if mb-summed? mb-fit else drop outcome-ok then ;
\ The digest: a natural number; the first record's decides the image.
: mb-digest ( value u -- outcome )
  swap c" digest" elab-member dup elab-natural? 0= if 2drop elab-malformed exit then
  swap if mb-later exit then mb-image? mb mb-image ! outcome-ok ;
: mb-next? ( n -- flag ) mb mb-last @ 1+ mb mb-exprs @ within ;
: mb-binder? ( e -- flag ) elab-tier expr-tag@ binder-tag? ;
\ The cursor moved on to export node n: its tier record.
: mb-step ( -- ) mb mb-t @ elab-tier expr-next mb mb-t ! 1 mb mb-k +! ;
: mb-to ( n -- e ) begin dup mb mb-k @ > while mb-step repeat drop mb mb-t @ ;
\ A listed node, in force, is its tier record (mb-to), a lambda or Pi.
: mb-keep ( n -- outcome )
  mb mb-image @ 0= if drop outcome-ok exit then
  mb-to dup mb-binder? 0= if drop mb-unfit exit then mb-records slab-push elab-roomed ;
: mb-node ( item -- outcome )
  elab-u32 ok-then? 0= if exit then
  dup mb-next? 0= if drop mb-unfit exit then dup mb mb-last ! mb-keep ;
: mb-nodes ( value u -- outcome )
  drop c" nodes" elab-member ['] mb-node elab-array-items ;
here 0 , ' mb-units , ' mb-exprs! , ' mb-complete! , ' mb-digest , ' mb-nodes ,
  0 , constant mb-form
mb-form elab-keys-here
  s" complete" counted, s" digest" counted, s" exprs" counted, s" nodes" counted,
  0 0 counted,
mb-form ' mb-clear s" merged_binders" elab-add-kind43 constant lf-merged-kind

\ ---- The question.
: mb-below? ( e k -- e flag ) mb-records slab-at @ over u< ;
: mb-listed? ( e -- flag )
  0 mb-records slab-count ['] mb-below? lower-bound
  dup mb-records slab-count < if mb-records slab-at @ = else 2drop false then ;
: mb-active? ( stage -- flag )
  elab-read-against? elab-format43? and mb mb-whole @ and mb mb-image @ and ;
\ A lambda or Pi of the records walked when the list was read (the
\ export's nodes, mb-image?): one the generator walked.
: mb-walked? ( e -- flag ) dup mb mb-bound @ u< if mb-binder? else drop false then ;
: mb-unlisted? ( e -- flag ) mb-listed? 0= ;
: mb-own? ( e -- flag ) dup mb-unlisted? swap mb-walked? and ;
: lf-merged-own? ( e stage -- flag ) mb-active? 0= if drop false exit then mb-own? ;

base !   \ the BASE this file was loaded with
