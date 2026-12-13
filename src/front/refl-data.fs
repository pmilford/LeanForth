\ The @[refl] lemmas of format 4.4 (batch 12, item S1; docs/programming/
\ ELABORATION_DATA.md, "Format 4.4: the refl lemmas and coe_decl"): a kind
\ added to front/elab-data.fs's reader with elab-add-kind-at 4, written by
\ scripts/export_simp.lean (reflRecords: Lean 4.35.0's reflExt, Meta/
\ Tactic/Rfl.lean:26-30, the tree applyRfl reads) and finished by scripts/
\ export_simp.py, which refuses a lemma or key the export lacks.
\
\ refl: name (a declaration), keys (one term: the attribute's DiscrTree.
\   mkPath of the relation, Rfl.lean:55), rank (its place under its root
\   key in the depth-first walk of reflExt's tree). Members, names, keys
\   and numbers are checked as elab-data.fs checks them (errors 10-14, 19,
\   22, 30); two lemmas of one root key with one rank, or a gap in a root
\   key's ranks, refuse that root at its first query (front/data-index.fs:
\   invalid), never read as no lemma.
\
\ - lf-refl-match ( e -- a n outcome ): reflExt's getMatch of e (Rfl.lean:
\   104; discr-tree.fs's lf-dtree-match, withReducible as getMatchCore): the
\   lemmas whose keys match, n cells from a (valid until the next query),
\   in Lean's order; unsupported for data older than 4.4, so that no
\   caller reads "no lemma" from data that does not carry the table.
\ - lf-refl-count ( -- n ); lf-refl@ ( r -- d ), lf-refl-keys ( r -- k n ),
\   lf-refl-rank ( r -- rank ). Unchecked: r below lf-refl-count.
\
\ Example (tests/front/refl-data.fs; Init's four lemmas):
\   s" ...init.elab.ndjson" lib digest elab-read .   \ 0
\   lf-refl-count .                                   \ 4
\
\ Untrusted: a lemma only proposes a proof the kernel checks. State: the
\ context slabs of the records (rfl-lemmas) and of a query's lemmas
\ (rfl-out), emptied by every reset of the data and each query; the
\ context record rfx (the index, made anew for each read of the data,
\ elab-generation). Not reentrant. Loads in decimal whatever BASE is,
\ then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/context.fs
require ./elab-data.fs
require ./simp-data.fs
require ./simp-set-data.fs
require ./eqn-data.fs          \ the lower levels' kinds first (elab-add-kind-at's order)
require ./merged-binders.fs
require ./data-index.fs
require ./meta-config.fs

begin-structure /rfl   \ a refl record
  /elab-value +field rfl-value   \ its keys and rank
  field: rfl-decl                \ the lemma
end-structure
/rfl context-slab: rfl-lemmas
1 cells context-slab: rfl-out
begin-structure /rfx
  /rix +field rfx-rix     \ the index of the records (data-index.fs)
  field: rfx-data         \ the elab-generation it was made from
end-structure
/rfx context-record: rfx
: rfl ( r -- addr ) rfl-lemmas slab-at ;
: rfl-rix ( -- rix ) rfx rfx-rix ;
:noname ( -- ) rfl-rix lf-rix-free ; context-teardown

\ ---- The record: name, keys, rank.
: rfl-name! ( value r -- outcome ) rfl rfl-decl sd-decl! ;
: rfl-keys! ( value r -- outcome ) rfl rfl-value false ss-keys ;
: rfl-rank! ( value r -- outcome ) rfl rfl-value ss-rank ;
: rfl-clear ( -- ) rfl-lemmas slab-clear rfl-out slab-clear ;
here 0 , ' rfl-lemmas , ' rfl-name! , ' rfl-keys! , ' rfl-rank! , 0 , constant rfl-form
rfl-form elab-keys-here
  s" keys" counted, s" name" counted, s" rank" counted, 0 0 counted,
rfl-form ' rfl-clear s" refl" 4 elab-add-kind-at constant refl-kind

: lf-refl-count ( -- n ) rfl-lemmas slab-count ;
: lf-refl@ ( r -- d ) rfl rfl-decl @ ;
: lf-refl-keys ( r -- k n ) rfl rfl-value elab-value-keys ;
: lf-refl-rank ( r -- rank ) rfl rfl-value elab-value-rank@ ;

\ ---- The index (data-index.fs's kind): every record a value, the tree
\ holding its lemma.
: rfl-count ( rix -- n ) drop lf-refl-count ;
: rfl-nth ( k rix -- r ) drop ;
: rfl-entry ( r -- d outcome ) lf-refl@ outcome-ok ;
\ Every lemma was checked when read: outcome.fs's drop-ok checks nothing more.
' rfl-count ' rfl-nth ' lf-refl-count ' lf-refl-keys ' lf-refl-rank ' drop-ok
  ' rfl-entry rix-kind, constant rfl-kind
\ The index of the data as read now: made anew after another read.
: rfl-same-data ( -- )
  elab-generation rfx rfx-data @ = if exit then
  rfl-rix lf-rix-free elab-generation rfx rfx-data ! ;
\ getMatchCore runs withReducible (DiscrTree/Main.lean:470).
: rfl-query ( e -- outcome )
  rfl-same-data rfl-out slab-clear rfl-kind rfl-rix lf-rix-kind!
  rfl-rix rfl-out ['] lf-rix-get-match lf-with-reducible ;
: rfl-found ( -- a n ) 0 rfl-out slab-at rfl-out slab-count ;
: lf-refl-match ( e -- a n outcome )
  4 elab-format-at? 0= if drop 0 0 outcome-unsupported exit then
  rfl-query rfl-found rot ;

base !   \ the BASE this file was loaded with
