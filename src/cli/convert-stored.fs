\ The library's stored statements for the binders Lean added to a theorem
\ (converter slice 1c; convert/implicit.fs, docs/user/CONVERT.md): binder
\ i of a constant's stored type, its name and Lean's kind (the elaboration
\ data's binder_kinds where it has them, as cli/check-lf.fs's lfc-count
\ reads them; else the export's), its type written as natural LeanForth,
\ and the constant's universe parameters. The type is written so that the
\ reader builds the same term: a constant applied with every binder given
\ (`a1 .. an @ NAME`, every argument as stored, instances too), a local
\ applied as `' NAME a $`, a sort as Prop, Type, `L Type` or `L Sort`
\ (levels: a name, `L n +`, `L M max`, `L M imax`), an arrow whose
\ binder its body does not use as `A B ->`. Any other term (a lambda, a
\ literal, a dependent or non-default inner binder, a level built on 0, a
\ constant applied to another count than its binders) stops the theorem:
\ a binder type the converter cannot write. And the structures' fields
\ dot notation reads (converter batch 1e; convert/dot.fs's cv-proj): the
\ elaboration data's projection records (Lean's getProjectionFnInfo?).
\ Sets convert/implicit.fs's and convert/dot.fs's deferred words; loaded
\ by src/load/cli.fs. Untrusted presentation of the library's terms.
\ State: the records cvs (the local the nearest outer binder is) and cvd
\ (the field sought), one binder type or field at a time per context.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/find.fs
require ./leanforth-convert.fs

\ ---- A binder of the stored type: the Pi i deep, its name and kind.
: cvs-pi ( e i -- e' flag ) \ e's binder i (a Pi), and whether it is there
  lfc-tier swap expr-pi-after 2dup expr-pi? nip ;
\ The elaboration data's kind of binder i: its record holds one per
\ leading Pi (the reader refuses one that does not fit, ed-lead-fits?).
: cvs-own ( d i -- kind true | false )
  ck-stage elab-read-against? 0= if 2drop false exit then
  swap elab-binder-kinds-of 0= if drop false exit then
  elab-binder-kinds drop swap cells + @ true ;
: cvs-kind ( d e i -- kind ) rot swap cvs-own if nip exit then lfc-tag tag-pi - ;
: cvs-name ( e -- c-addr u ) \ the binder's name; empty for an anonymous or hygienic one
  lfc-tier expr-payload@ dup lfc-tier name-tag@ tag-name-str <> if drop 0 0 exit then
  cvl-spell ;
: cvs-pi-of ( d i -- e flag ) swap ck-stage staged-type@ swap cvs-pi ; \ d's binder i
\ Lean's name of binder i: the elaboration data's (format 4.5's
\ binder_names, front/name-data.fs) where the export's is another
\ theorem's (lean4export shares the node), else the export's.
: cvs-data-name ( d i -- c-addr u true | false )
  ck-stage elab-read-against? 0= if 2drop false exit then
  swap lf-names-of if swap lf-names-at true else drop false then ;
: cvs-name-of ( d i e -- c-addr u ) >r cvs-data-name if r> drop else r> cvs-name then ;
: cvs-binder ( d i -- n-addr n-u kind true | false )
  2dup cvs-pi-of 0= if drop 2drop false exit then
  >r 2dup r@ cvs-name-of 2swap r> swap cvs-kind true ;
: cvs-universe ( d i -- n-addr n-u true | false ) \ d's universe parameter i
  over lfc-universes over u> 0= if 2drop false exit then
  swap ck-stage staged-params@ ck-stage stage-tuples tuple-item cvl-spell true ;
: cvs-decl ( c-addr u i -- d i true | i false ) >r cvl-decl r> swap ;
:noname ( c-addr u i -- n-addr n-u kind true | false )
  cvs-decl if cvs-binder else drop false then ; is cv-binder
:noname ( c-addr u i -- n-addr n-u true | false )
  cvs-decl if cvs-universe else drop false then ; is cv-universe

\ ---- Its type as natural LeanForth.
begin-structure /cvs
  field: cvs-top   \ the local the binder just outside the type is
  \ The binder's own name (empty: hidden), in the buffer cvl-spell
  \ writes too: read before a level is spelled.
  2 cells +field cvs-called
end-structure
/cvs context-record: cvs
: cvs-cannot ( -- ) c" a binder type the converter cannot write" cv-stop-kept ;
defer cvs-term ( e d -- )   \ e under d arrows of its own
\ Bound variable k under d arrows: an arrow's (k < d: it is used, so
\ dependent) is refused; else the local the k-d-th binder out is.
: cvs-local ( e d -- c-addr u )
  swap lfc-tier expr-a@ swap - dup 0< if cvs-cannot then cvs cvs-top @ swap -
  cv-local-name ;
: cvs-bvar ( e d -- ) cvs-local cv-tick ;
: cvs-ltag ( l -- tag ) lfc-tier level-tag@ ;
: cvs-succs ( l -- l' n ) \ below its successors, and how many
  0 swap begin dup cvs-ltag tag-level-succ = while lfc-tier level-a@ swap 1+ swap repeat
  swap ;
: cvs-level-name ( l -- c-addr u ) lfc-tier level-name@ cvl-spell ;
: cvs-declared? ( l -- flag ) cvs-level-name cv-univs cv-listed? ;
\ A universe left to elaboration (implicit.fs's cv-left?) is not written.
: cvs-param ( l -- )
  dup cvs-declared? 0= if c" a universe Lean leaves to elaboration" cv-stop-kept then
  cvs-level-name cv-writable cv-word ;
defer cvs-level ( l -- )
: cvs-two ( l -- ) dup lfc-tier level-a@ cvs-level lfc-tier level-b@ cvs-level ;
: cvs-base ( l -- ) \ a level that is no successor: a name, max, imax
  dup cvs-ltag dup tag-level-param = if drop cvs-param exit then
  dup tag-level-max = if drop cvs-two s" max" cv-word exit then
  tag-level-imax = if cvs-two s" imax" cv-word exit then cvs-cannot ;
:noname ( l -- ) cvs-succs swap cvs-base ?dup if u>decimal cv-word s" +" cv-word then ;
is cvs-level
: cvs-zero? ( l -- flag ) cvs-ltag tag-level-zero = ;
: cvs-type ( l -- ) \ Sort (L+1): Type, or L Type
  lfc-tier level-a@ dup cvs-zero? if drop else cvs-level then s" Type" cv-word ;
: cvs-sort ( e -- )
  lfc-tier expr-a@ dup cvs-zero? if drop s" Prop" cv-word exit then
  dup cvs-ltag tag-level-succ = if cvs-type exit then cvs-level s" Sort" cv-word ;
: cvs-$ ( -- ) s" $" cv-word ;
\ e's last n arguments, the first first, each at depth d, xt after each.
: cvs-args ( e d n xt -- )
  over 0= if 2drop 2drop exit then
  2>r over lfc-tier expr-a@ over 2r@ swap 1- swap recurse
  swap lfc-tier expr-b@ swap cvs-term 2r> nip execute ;
: cvs-count ( name -- n ) -1 swap lfc-decl if nip lfc-all then ; \ binders; -1: unknown
: cvs-const ( e d f n -- ) \ a constant with every binder given: a1 .. an @ NAME
  over lfc-tier expr-a@ dup >r cvs-count over <> if cvs-cannot then
  nip ['] noop cvs-args r> cvl-spell cv-as-read s" @" cv-pair ;
: cvs-local-app ( e d f n -- ) >r over cvs-local cv-tick r> ['] cvs-$ cvs-args ;
: cvs-app ( e d -- )
  over lfc-tier expr-app-spine over lfc-tag dup tag-const = if drop cvs-const exit then
  tag-bvar = if cvs-local-app exit then cvs-cannot ;
: cvs-arrow ( e d -- ) \ a default binder its body does not use
  over lfc-tag tag-pi <> if cvs-cannot then
  over lfc-tier expr-a@ over cvs-term swap lfc-tier expr-b@ swap 1+ cvs-term
  s" ->" cv-word ;
:noname ( e d -- )
  over lfc-tag dup tag-bvar = if drop cvs-bvar exit then
  dup tag-sort = if 2drop cvs-sort exit then
  dup tag-const = over tag-app = or if drop cvs-app exit then
  tag-pi tag-let within if cvs-arrow exit then cvs-cannot ;
is cvs-term
64 constant cvs-deepest   \ a type deeper than this is not walked (the host's recursion)
: cvs-deep? ( t -- flag ) lfc-tier expr-data@ lf-data-depth cvs-deepest > ;
: cvs-written ( t -- ) dup cvs-deep? if cvs-cannot then 0 cvs-term ;
\ A binder Lean bound itself whose type holds a universe left to
\ elaboration (implicit.fs's cv-left?), in a sort the type would write (a
\ sort, an application's function or argument, a binder's domain or body:
\ α : Sort u_1, m : Type u_1 → Type u_2): Lean bound it {α : ?T}, ?T a
\ type metavariable elaboration assigns (TermElabM.lean:2000-2003),
\ written `_`. A hidden one (the type Lean gave an auto-bound name,
\ addAutoBoundImplicits) and a `variable`'s binder (Lean elaborates it
\ from the variable's own text, which the library does not keep) are
\ written as stored, where such a universe stops.
: cvs-max? ( l -- flag ) cvs-ltag dup tag-level-max = swap tag-level-imax = or ;
: cvs-left-level? ( l -- flag ) \ a universe in it left to elaboration
  cvs-succs drop dup cvs-ltag tag-level-param = if cvs-declared? 0= exit then
  dup cvs-max? 0= if drop false exit then
  dup lfc-tier level-a@ recurse swap lfc-tier level-b@ recurse or ;
: cvs-parts? ( e tag -- e flag ) \ an application or a binder: two parts
  dup tag-app = swap tag-pi tag-let within or ;
: cvs-left-in? ( e -- flag ) \ the depth cvs-written allows
  dup lfc-tag dup tag-sort = if drop lfc-tier expr-a@ cvs-left-level? exit then
  cvs-parts? 0= if drop false exit then
  dup lfc-tier expr-a@ recurse swap lfc-tier expr-b@ recurse or ;
: cvs-left-type? ( t -- flag )
  dup cvs-deep? if drop false exit then cvs-left-in? ;
: cvs-as-stored? ( -- flag ) \ hidden, or a `variable`'s
  cvs cvs-called 2@ dup 0= if 2drop true else parse-variables text-among? then ;
: cvs-hole? ( t -- flag ) cvs-as-stored? 0= swap cvs-left-type? and ; \ its name first
: cvs-binder-of ( t -- ) dup cvs-hole? if drop s" _" cv-word else cvs-written then ;
:noname ( c-addr u i base -- )
  over + 1- cvs cvs-top ! cvs-decl drop 2dup cvs-binder 2drop cvs cvs-called 2!
  cvs-pi-of drop lfc-tier expr-a@ cvs-binder-of ;
is cv-binder-type

\ ---- Whether binder j's type mentions binder k < j (convert/named.fs's
\ cv-depends?): Lean's exprDependsOn on the type cleaned of its
\ annotations (findNamedArgDependsOn?, Elab/App.lean:320-339;
\ Expr.lean:1739-1756: optParam α d and autoParam α t are α, outParam α
\ and semiOutParam α too), here the bound variable j-1-k in binder j's
\ domain. A form other than a variable, a sort, a constant, a literal, an
\ application or a binder (a let, mdata, a projection), or a domain
\ deeper than cvs-deepest, stops the theorem.
defer cvs-uses? ( e i -- flag )   \ e mentions bound variable i (one more under a binder)
: cvs-part-uses? ( e i -- flag ) \ an application's two parts, a binder's domain and body
  2dup swap lfc-tier expr-a@ swap cvs-uses? if 2drop true exit then
  over lfc-tag tag-app <> - swap lfc-tier expr-b@ swap cvs-uses? ;
:noname ( e i -- flag )
  over lfc-tier expr-data@ lf-data-loose over > 0= if 2drop false exit then
  over lfc-tag dup tag-bvar = if drop swap lfc-tier expr-a@ = exit then
  cvs-parts? 0= if cvn-unplaced then cvs-part-uses? ;
is cvs-uses?
: cvs-annotation ( e -- n ) \ the arguments of the annotation heading e, or 0
  cvl-head dup cvl-default? if drop 2 exit then
  dup s" outParam" cvl-name = swap s" semiOutParam" cvl-name = or 1 and ;
: cvs-strip ( e -- e' true | e false ) \ consumeTypeAnnotations' one step
  dup cvs-annotation ?dup 0= if false exit then
  over lfc-tier expr-app-spine nip over <> if drop false exit then
  1- 0 ?do lfc-tier expr-a@ loop lfc-tier expr-b@ true ;
: cvs-cleaned ( e -- e ) begin cvs-strip 0= until ;
:noname ( k j c-addr u -- flag )
  cvl-decl 0= if cvn-unplaced then over cvs-pi-of 0= if cvn-unplaced then
  lfc-tier expr-a@ cvs-cleaned dup cvs-deep? if cvn-unplaced then
  -rot swap - 1- cvs-uses? ;
is cv-depends?

\ ---- Field k of the structure t: the projection record whose index is k
\ and whose constructor is t's (a constructor's name is its type's and
\ one part more); a class's, a subobject's (format 4.5's tag), or not
\ known to be none (older data, cv-field-unknown). Without data, a type
\ that Lean's isStructureLike refuses (another kind of declaration, a
\ recursive type, indices, not one constructor) is surely no structure;
\ another is not known to be none.
begin-structure /cvd  field: cvd-type  field: cvd-k  end-structure
/cvd context-record: cvd
: cvd-of-type? ( ctor -- flag )
  ck-stage staged-name@ lfc-tier name-prefix@ cvd cvd-type @ = ;
: cvd-field? ( x p -- x flag ) elab-projection@ cvd cvd-k @ = nip swap cvd-of-type? and ;
: cvd-subobject ( d -- kind ) cvl-names? 0= if drop cv-field-unknown exit then
  elab-tag-subobject elab-tagged? cv-field-subobject and ;
: cvd-kind ( p -- kind ) dup elab-projection-class? cv-field-class and cv-field-one or
  swap elab-projection-decl cvd-subobject or ;
: cvd-named ( p -- c-addr u kind )
  dup elab-projection-decl ck-stage staged-name@ cvl-spell rot cvd-kind ;
: cvd-item ( d i -- u ) swap ck-stage staged-item ;
: cvd-one-ctor? ( d -- flag )
  more-type-ctors cvd-item ck-stage stage-tuples tuple-length 1 = ;
: cvd-like? ( d -- flag ) \ Lean's isStructureLike
  dup ck-stage staged-kind@ kind-type = over ck-stage staged-rec? 0= and
  over more-type-indices cvd-item 0= and if cvd-one-ctor? else drop false then ;
\ No data: a structure-like type not known to be no structure.
: cvd-unread ( t-addr t-u -- c-addr u kind )
  cvl-decl if cvd-like? else false then cv-field-unknown and 0 0 rot ;
:noname ( t-addr t-u k -- c-addr u kind )
  ck-stage elab-read-against? 0= if drop cvd-unread exit then
  cvd cvd-k ! cvl-name cvd cvd-type ! 0 elab-projection elab-count ['] cvd-field?
  find-index if cvd-named else 0 0 0 then ;
is cv-proj

base !   \ the BASE this file was loaded with
