\ The imports of a file with a `module` header, when its user trusts them (elab
\ --trust-imports, ADR 0026): the second check (recheck.fs) is not made, and the slots of
\ the first are the verdicts. That check saw a hidden proof or body as an axiom. This
\ module says which axioms are only that, and what is asked of an import's slot for it to
\ count in the finished file. On the trust boundary: a constant taken for hidden that is a
\ true axiom would be left out of what a declaration depends on.
\
\ An import's slot is believed when it is an axiom and its constant in the private part of
\ its module, which Lean has read already, is no axiom. Only the kind is read there: that
\ the two parts agree is not asked, nor is anything of the hidden proof. One that the
\ private part has as an axiom, or lacks, counts as an axiom.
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
\   imports-believed ( env kenv -- outcome )  after the first check of the file whose
\       final environments these are (borrowed until recheck-free), its session still
\       open: the slots marked. Not ok when the parts of the modules do not pair
\       (invalid), or when the first check read those of other imports than the finished
\       file's (unsupported); recheck-why says why
\   believed? ( d -- flag )  the slot d is a hidden proof or body, not checked; false for
\       every slot when imports-believed was not run
\   imports-shown ( d -- )  settle's rule for an import's slot, after imports-believed
\
\ Example (cli/elab.fs):
\   env kenv imports-believed ok? if kenv ['] imports-shown public settle ... then
\
\ State: recheck.fs's context record (rv-believed, a cell a slot) and settled.fs's.

base @ decimal
require ./recheck.fs
require ./settled.fs

bridge-open
lf-bridge-private set-current
\ The arrays of a header that the index of the modules is made of: regions, modules and
\ the data that Lean read of each.
: same-field? ( header1 header2 k -- flag ) tuck ctor-get -rot ctor-get = ;
: same-reads? ( header1 header2 -- flag )
  2dup 2 same-field? >r  2dup 3 same-field? >r  6 same-field? r> r> and and ;
\ The first check indexed the modules when it first needed a hidden constant, or never.
: not-begun ( outcome s -- outcome ) rv rv-why ! ;
: other-reads-text ( -- s )
  s" the file's code added to an environment of its own, with other imports than the "
  msg-new s" finished file's" msg+ ;
: paired-now ( env kenv -- outcome )
  imports-paired dup ok? 0= if unpaired-text not-begun then ;
: parts-known ( env kenv -- outcome )
  rv rv-header @ 0= if paired-now exit then
  rv rv-kenv ! rv rv-env !  header dup if rv rv-header @ same-reads? then
  if outcome-ok else outcome-unsupported other-reads-text not-begun then ;

\ ---- A constant as its module has it: in its private part, and as Lean read it.
: private-one ( name -- cinfo | 0 )
  dup dup home tuck sees? if mp-find-in else drop mp-find then 0= if 0 then ;
: data-one ( name -- cinfo | 0 )
  dup home dup modules array-size u< if
    module-datas swap array-uget-borrowed md-find 0= if 0 then else 2drop 0 then ;

\ ---- Which slots are believed.
\ An unsafe constant proves nothing: shown as an axiom, it stays one.
: proof-like? ( cinfo -- flag ) dup axiom? swap cinfo-unsafe? or 0= ;
: hides? ( name cinfo -- flag )
  axiom? 0= if drop false exit then private-one dup if proof-like? then ;
: believed-mark ( d -- )
  dup ks-library? 0= if drop exit then
  dup slot-lean-name {: d n :}
  n ks-library-of ?dup if n swap hides? d rv rv-believed slab-at ! then  n dec ;
: marked ( -- )
  lf-input-count rv rv-believed cells-zeroed  lf-input-count 0 ?do i believed-mark loop ;
lf-bridge set-current
: believed? ( d -- flag )
  dup rv rv-believed slab-count < if rv rv-believed slab-at @ else drop false then ;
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
