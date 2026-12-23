\ The imports of a file with a `module` header, when its user trusts them (elab
\ --trust-imports, ADR 0026): the second check (recheck.fs) is not made, and the slots of
\ the first are the verdicts. That check saw a hidden proof or body as an axiom. This
\ module says which axioms are only that, and what is asked of an import's slot for it to
\ count in the finished file. On the trust boundary: a constant taken for hidden that is a
\ true axiom would be left out of what a declaration depends on.
\
\ An import's slot is believed when it is an axiom and its constant in the private part
\ of its module, which Lean has read already, has the same statement and is no axiom.
\ The proof is not read, nor is it asked whether the two parts agree on a body that the
\ file sees. One that the private part has as an axiom, as unsafe or partial, with
\ another statement or not at all counts as an axiom.
\ The modules are those that Lean's import of the file's text read, before the file's
\ first command: Lean code of the file can neither add one nor change what one holds
\ (but by code that writes into memory). When the finished file has others, in the
\ kernel's copy of the header or in the one that Lean writes the module from, nothing
\ counts.
\ An import's slot is that of the finished file when
\   - each name that a declaration of the file used meant the very object that the final
\     Environment has under it (ADR 0024 R5; recheck.fs's `meant`);
\   - and that constant is what its module shows, by the data that Lean itself read of it,
\     or is hidden there by the axiom that the slot has (compare.fs's shown-as?);
\   - or, when the file does not see it, a body that it sees names it: the slot is then
\     the axiom in place of the private part's constant.
\ Else it is changed, foreign or dropped, as settled.fs calls them.
\
\ Words (lf-bridge):
\   imports-noted ( -- )  before Lean's front end is run: what its first import, the
\       one of the file's text, reads is kept (profile.fs's after-import)
\   imports-believed ( env kenv -- outcome )  after the first check of the file whose
\       final environments these are (borrowed until recheck-free), its session still
\       open: the slots marked. Not ok when the parts of the modules do not pair
\       (invalid), when the finished file's imports are not those of its text, or when the
\       first check read those of others (unsupported); recheck-why says why
\   believed? ( d -- flag )  the slot d is a hidden proof or body, not checked; false for
\       every slot when imports-believed was not run
\   imports-shown ( d -- )  settle's rule for an import's slot, after imports-believed
\
\ Example (cli/elab.fs):
\   imports-noted ... front-end ...
\   env kenv imports-believed ok? if kenv ['] imports-shown public settle ... then
\
\ State: recheck.fs's context record (rv-first; rv-believed, a cell a slot) and
\ settled.fs's.

base @ decimal
require ./profile.fs
require ./recheck.fs
require ./settled.fs

bridge-open
import: environment-header Lean.Environment.header   ( env -- header )
lf-bridge-private set-current
\ The arrays of a header that say what was imported: the imports, and of each module the
\ entry, the data that Lean read and the regions where its parts lie.
: same-reads? ( header1 header2 -- flag )
  2dup ['] header-imports 2each = >r  2dup ['] header-modules 2each = >r
  2dup ['] header-datas 2each = >r  ['] header-regions 2each = r> r> r> and and and ;
\ The header that Lean's import of the file's text gives, held before the file's first
\ command runs: what Lean code of the file makes of it later is another object.
\ (An import that failed gives an error, which Lean reports: no header.)
: first-noted ( r -- )
  dup obj-tag 1 <> if drop exit then
  0 ctor-get counted to-kernel-env
  dup kenv-header ?dup if counted rv rv-first ! then dec ;
\ The finished file's imports are those that Lean made for its text.
: not-first-text ( -- s )
  s" the file's code changed what the file imports, so what its imports hide cannot be "
  msg-new s" believed" msg+ ;
\ The first check indexed the modules when it first needed a hidden constant, or never.
: not-begun ( outcome s -- outcome ) rv rv-why ! ;
: first-reads? ( header -- flag )
  rv rv-first @ 2dup and if same-reads? else 2drop false then ;
\ (Lean code can change either copy of the header alone.)
: written-reads? ( -- flag )
  rv rv-env @ environment-header dup first-reads? swap dec ;
: imports-kept ( -- outcome )
  header first-reads? written-reads? and
  if outcome-ok else outcome-unsupported not-first-text not-begun then ;
: other-reads-text ( -- s )
  s" the file's code added to an environment of its own, with other imports than the "
  msg-new s" finished file's" msg+ ;
: same-as-read ( -- outcome )
  rv rv-header @ header same-reads?
  if outcome-ok else outcome-unsupported other-reads-text not-begun then ;
: paired-now ( env kenv -- outcome )
  imports-paired dup ok? 0= if unpaired-text not-begun then ;
: parts-known ( env kenv -- outcome )
  2dup rv rv-kenv ! rv rv-env !
  imports-kept dup ok? 0= if nip nip exit then drop
  rv rv-header @ if 2drop same-as-read else paired-now then ;

\ ---- A constant as its module has it: in its private part, and as Lean read it.
\ (The number is Lean's word for it: it need not be one of a module.)
: shown-in? ( name number -- flag ) dup mp-modules u< if sees? else 2drop false then ;
: private-one ( name -- cinfo | 0 )
  dup dup home tuck shown-in? if mp-find-in else drop mp-find then 0= if 0 then ;
: data-one ( name -- cinfo | 0 )
  dup home dup modules array-size u< if
    module-datas swap array-uget-borrowed md-find 0= if 0 then else 2drop 0 then ;

\ ---- Which slots are believed.
\ (shown-as? is false for an axiom that says something else than the constant behind it,
\ and for a safe one before an unsafe or partial constant, which proves nothing.)
: hides? ( name cinfo -- flag )
  tuck axiom? 0= if 2drop false exit then
  private-one tuck shown-as? if axiom? 0= else drop false then ;
: believed-mark ( d -- )
  dup ks-library? 0= if drop exit then
  dup slot-lean-name {: d n :}
  n ks-library-of ?dup if n swap hides? d rv rv-believed slab-at ! then  n dec ;
: marked ( -- )
  lf-input-count rv rv-believed cells-zeroed  lf-input-count 0 ?do i believed-mark loop ;
lf-bridge set-current
: believed? ( d -- flag )
  dup rv rv-believed slab-count < if rv rv-believed slab-at @ else drop false then ;
: imports-noted ( -- ) ['] first-noted after-import ;
: imports-believed ( env kenv -- outcome ) parts-known dup ok? if marked then ;
lf-bridge-private set-current

\ ---- What the finished file says of an import's slot, whose constant is cinfo.
: met-otherwise? ( name -- flag ) dup meant nmap@ if swap seen <> else drop false then ;
: other-now? ( name cinfo -- flag )
  over met-otherwise? if 2drop true exit then
  swap seen dup if shown-as? 0= else 2drop false then ;
: data-shows? ( name cinfo -- flag )
  swap data-one 2dup shown-as? if 2drop true exit then
  dup if same-theorem? else 2drop false then ;
\ Where the slot is noted, or 0: all is well.
: import-fault ( name cinfo -- slab | 0 )
  2dup other-now? if 2drop st st-changed exit then
  over seen 0= if swap private-one shown-as? if 0 else st st-dropped then exit then
  data-shows? if 0 else st st-foreign then ;
lf-bridge set-current
: imports-shown ( d -- )
  dup slot-lean-name {: d n :}
  n dup ks-library-of import-fault ?dup if d d rot found! then  n dec ;
bridge-close
base !
