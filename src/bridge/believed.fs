\ The imports of a file with a `module` header, when its user trusts them (elab
\ --trust-imports, ADR 0026): the second check (recheck.fs) is not made, and the slots of
\ the first are the verdicts. That check saw a hidden proof or body as an axiom. This
\ module says which axioms are only that, and what is asked of an import's slot for it to
\ count in the finished file. On the trust boundary: a constant taken for hidden that is a
\ true axiom would be left out of what a declaration depends on.
\
\ An import's slot is believed when it is an axiom and its constant in the private part
\ of its module, which Lean has read already, has the same statement and is no axiom.
\ The proof is not read then, nor is it asked whether the two parts agree on a body that
\ the file sees. One that the private part has as an axiom, as unsafe or partial, with
\ another statement or not at all counts as an axiom.
\ The modules are those that Lean's import of the file's text read (text-imports.fs):
\ when the finished file has others, nothing counts.
\ An import's slot is that of the finished file when
\   - each name that a declaration of the file used meant the very object that the final
\     Environment has under it (ADR 0024 R5; recheck.fs's `meant`);
\   - and that constant is what its module shows, by the data that Lean itself read of it,
\     or is hidden there by the axiom that the slot has (compare.fs's shown-as?); or is a
\     theorem that a later module shows, and hidden there with the same proof;
\   - or, when the file does not see it, a body that it sees names it: the slot is then
\     the axiom in place of the private part's constant.
\ Else it is changed, foreign or dropped, as settled.fs calls them.
\
\ Words (lf-bridge):
\   imports-believed ( env kenv -- outcome )  after the first check of the file whose
\       final environments these are (borrowed until recheck-free), its session still
\       open: the slots marked. Not ok when the parts of the modules do not pair
\       (invalid), or when the finished file's imports are not those of its text
\       (unsupported); recheck-why says why
\   believed? ( d -- flag )  the slot d is a hidden proof or body, not checked; false for
\       every slot when imports-believed was not run
\   imports-shown ( d -- state )  settle's rule for an import's slot
\
\ Example (cli/elab.fs):
\   ... front-end ...
\   env kenv imports-believed ok? if kenv ['] imports-shown public settle ... then
\
\ State: recheck.fs's context record (rv-believed, a cell a slot) and settled.fs's.

base @ decimal
require ./recheck.fs
require ./settled.fs
require ./text-imports.fs

bridge-open
lf-bridge-private set-current
\ The finished file's imports are those that Lean made for its text.
: not-first-text ( -- s )
  s" the file's code changed or reloaded what the file imports, so what its imports hide "
  msg-new s" cannot be believed" msg+ ;
\ The first check indexed the modules of the text when it first needed a hidden constant
\ (recheck.fs's parts-ready), or never.
: not-begun ( outcome s -- outcome ) rv rv-why ! ;
: imports-kept ( -- outcome )
  rv rv-env @ rv rv-kenv @ text-imports?
  if outcome-ok else outcome-unsupported not-first-text not-begun then ;
: paired-now ( env kenv -- outcome )
  imports-paired dup ok? 0= if unpaired-text not-begun then ;
: parts-known ( env kenv -- outcome )
  env-source rv rv-source !  2dup rv rv-kenv ! rv rv-env !
  imports-kept dup ok? 0= if nip nip exit then drop
  rv rv-paired @ if 2drop outcome-ok else paired-now then ;

\ ---- A constant as its module has it: in its private part, and as Lean read it.
\ (The number is Lean's word for it: it need not be one of a module.)
: shown-in? ( name number -- flag ) dup mp-modules u< if sees? else 2drop false then ;
: private-one ( name -- cinfo | 0 )
  dup dup home tuck shown-in? if mp-find-in else drop mp-find then 0= if 0 then ;
: data-one ( name -- cinfo | 0 )
  dup home dup modules array-size u< if
    module-datas swap array-uget-borrowed shown-in else 2drop 0 then ;

\ ---- Which slots are believed.
\ (An unsafe or partial constant proves nothing, whatever its axiom says. shown-as? is
\ false for an axiom that says something else than the constant behind it.)
: proof-behind? ( real|0 -- flag ) dup if dup axiom? swap left-out? or 0= then ;
: hides-proof? ( name cinfo -- flag )
  tuck axiom? 0= if 2drop false exit then
  private-one tuck shown-as? swap proof-behind? and ;
: believed-mark ( d -- )
  dup ks-library? 0= if drop exit then
  dup slot-lean-name {: d n :}
  n ks-library-of ?dup if n swap hides-proof? d rv rv-believed slab-at ! then  n dec ;
: all-marked ( -- )
  lf-input-count rv rv-believed cells-zeroed  lf-input-count 0 ?do i believed-mark loop ;
lf-bridge set-current
: believed? ( d -- flag )
  dup rv rv-believed slab-count < if rv rv-believed slab-at @ else drop false then ;
: imports-believed ( env kenv -- outcome ) parts-known dup ok? if all-marked then ;
lf-bridge-private set-current

\ ---- What the finished file says of an import's slot, whose constant is cinfo.
: met-otherwise? ( name -- flag ) dup meant nmap@ if swap seen <> else drop false then ;
: other-now? ( name cinfo -- flag )
  over met-otherwise? if 2drop true exit then
  swap seen dup if shown-as? 0= else 2drop false then ;
\ A theorem that the module named hides behind an axiom, data, and a later module shows:
\ Lean puts the theorem in the axiom's place and names the first module still
\ (subsumesInfo, Environment.lean 2269). It is what that module holds when the hidden
\ theorem is equal in all, the proof too, as two objects of one check are elsewhere
\ (taken.fs): what the kernel checked is then that proof. That alone does not make the
\ axioms the same, as that module can prove a theorem that the proof names in another
\ way: `settle` asks this of every constant used, and one that fails takes all over it
\ with it (settled.fs, from-use).
: hidden-twin? ( name cinfo data -- flag )
  over hidden-as? over thm? and 0= if 2drop false exit then
  swap private-one one-declared? ;
: data-shows? ( name cinfo -- flag )
  over data-one {: name cinfo data :}
  cinfo data shown-as? if true exit then  data 0= if false exit then
  cinfo data same-theorem? if true exit then  name cinfo data hidden-twin? ;
: import-stands ( name cinfo -- state )
  2dup other-now? if 2drop state-changed exit then
  over seen 0=
  if swap private-one shown-as? state-dropped else data-shows? state-foreign then
  swap if drop state-same then ;
lf-bridge set-current
: imports-shown ( d -- state )
  slot-lean-name {: n :}  n dup ks-library-of import-stands  n dec ;
bridge-close
base !
