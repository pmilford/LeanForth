\ The names of format 4.5 (converter batch 1e; docs/programming/
\ ELABORATION_DATA.md, "Format 4.5: protected names, aliases and binder
\ names"): two kinds added to front/elab-data.fs's reader with
\ elab-add-kind-at 5 (the third part, Lean's protected marks, is
\ elab-data.fs's tag elab-tag-protected), written by scripts/
\ export_simp.lean and finished by scripts/export_simp.py.
\
\ alias: name (a name, a declaration's or not), target (a declaration):
\   an entry of Lean's alias table, which `export` fills (ResolveName.lean:
\   56-92: `export A (x)` in namespace B makes B.x stand for A.x).
\ binder_names: name (a theorem, once: error 55), names (one a leading
\   Pi binder of its type, in order: else error 37; [] is the anonymous
\   name): Lean's own names where the export's differ (lean4export shares
\   one node among expressions equal up to binder names).
\ Members, names and kinds are checked as elab-data.fs checks them (errors
\ 10-14, 22). A name is kept as its text, its parts joined by dots; one
\ with a number part (a hygienic name) as the empty text, which the
\ converter treats as it treats a stored hygienic binder name
\ (cli/convert-stored.fs's cvs-name).
\
\ - lf-names-data? ( -- flag ) the data read is of format 4.5 or later, so
\   its protected tags and aliases are all of Lean's.
\ - lf-alias-each ( c-addr u xt -- ) runs xt ( t-addr t-u d -- ) on the
\   target of each alias named c-addr u, its name's text and its
\   declaration, in file order (a linear search: Init has few); xt must not
\   call lf-alias-each.
\ - lf-names-of ( d -- b true | false ) theorem d's record;
\   lf-names-at ( b i -- c-addr u ) its name of binder i (unchecked: i
\   below the count of the type's leading binders), valid until the data
\   is read again or reset.
\
\ Example (tests/front/name-data.fs; a slice of Init):
\   s" ...elab.ndjson" lib digest elab-read .   \ 0
\   s" min" ' .target lf-alias-each            \ Min.min
\
\ Untrusted: an alias or a name only says how a text is read; the kernel
\ checks what is built with it. State: the context slabs of the records
\ (nd-aliases, nd-binders), of their names' places (nd-spans) and texts
\ (nd-texts), a context memo of each theorem's record (nd-index), all
\ emptied by every reset of the data, and the context record nd (the
\ name being read; the search's name and xt). Loads in decimal whatever
\ BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/slab.fs
require ../lib/memo.fs
require ../lib/context.fs
require ./elab-data.fs
require ./simp-data.fs
require ./refl-data.fs         \ the lower levels' kinds first (elab-add-kind-at's order)

begin-structure /nd-alias      \ an alias record
  2 cells +field nda-name      \ its name's place in nd-texts: offset, length
  2 cells +field nda-target-text
  field: nda-target            \ the declaration it stands for
end-structure
begin-structure /nd-binders    \ a binder_names record
  field: ndb-decl              \ the theorem
  2 cells +field ndb-names     \ its names' first place in nd-spans, and count
end-structure
begin-structure /nd
  field: nd-start   field: nd-numbered   \ the name being read: its offset; a number part
  2 cells +field nd-query   field: nd-each  \ lf-alias-each's name and xt
end-structure
/nd-alias context-slab: nd-aliases
/nd-binders context-slab: nd-binders
2 cells context-slab: nd-spans
1 chars context-slab: nd-texts
/memo context-record: nd-index
/nd context-record: nd
:noname ( -- ) nd-index memo-free ; context-teardown
: nda ( i -- addr ) nd-aliases slab-at ;
: ndb ( b -- addr ) nd-binders slab-at ;
: nd-clear ( -- )
  nd-aliases slab-clear nd-binders slab-clear nd-spans slab-clear nd-texts slab-clear
  nd-index memo-clear ;
: lf-names-data? ( -- flag ) 5 elab-format-at? ;

\ ---- A name's text at the end of nd-texts, its parts joined by dots: its
\ offset and length (0 for a name with a number part, or none).
: nd-put ( c-addr u -- outcome )
  dup nd-texts slab-claim elab-roomed ok-then? if nd-texts slab-at swap move outcome-ok
  else nip nip then ;
: nd-dot ( -- outcome )
  nd-texts slab-count nd nd-start @ = if outcome-ok else s" ." nd-put then ;
: nd-string ( c-addr u -- outcome ) nd-dot dup ok? if drop nd-put else nip nip then ;
: nd-part ( item -- outcome )
  dup elab-string if rot drop nd-string exit then
  elab-natural? if true nd nd-numbered ! outcome-ok else elab-malformed then ;
: nd-numbered-cut ( -- ) nd nd-numbered @ if nd nd-start @ nd-texts slab-cut then ;
: nd-span ( -- at u ) nd nd-start @ nd-texts slab-count over - ;
: nd-text ( index -- at u outcome )
  nd-texts slab-count nd nd-start ! false nd nd-numbered !
  ['] nd-part elab-array-items nd-numbered-cut nd-span rot ;
: nd-text@ ( at u -- c-addr u ) swap nd-texts slab-at swap ;
\ A name that must have parts (an alias's, its target's), into the field at a-addr.
: nd-named! ( index a-addr -- outcome )
  over elab-name-shape dup ok? if drop >r nd-text r> swap >r 2! r> else nip nip then ;

\ ---- alias: name, target.
: nda-name! ( value i -- outcome ) nda nda-name swap c" name" elab-member swap nd-named! ;
: nda-target-text! ( value i -- outcome )
  nda nda-target-text swap c" target" elab-member swap nd-named! ;
: nda-target! ( value i -- outcome )
  nda nda-target swap c" target" elab-member elab-decl sd-at! ;
here 0 , ' nd-aliases , ' nda-name! , ' nda-target-text! , ' nda-target! , 0 ,
constant nda-form
nda-form elab-keys-here  s" name" counted, s" target" counted, 0 0 counted,
nda-form ' nd-clear s" alias" 5 elab-add-kind-at constant nd-alias-kind

: nd-alias-at ( i -- )
  dup nda nda-name 2@ nd-text@ nd nd-query 2@ compare if drop exit then
  nda dup nda-target-text 2@ nd-text@ rot nda-target @ nd nd-each @ execute ;
: lf-alias-each ( c-addr u xt -- )
  nd nd-each ! nd nd-query 2! nd-aliases slab-count 0 ?do i nd-alias-at loop ;

\ ---- binder_names: name (a theorem, once), names (one a leading binder).
: nd-ready ( -- outcome )
  nd-index memo-live? if outcome-ok else 1 1 nd-index memo-init then ;
: ndb-ready ( value b -- outcome ) 2drop nd-ready elab-roomed ;
: ndb-once ( d -- d outcome )
  dup 0 nd-index memo-at if elab-e-names-twice elab-refuse else outcome-ok then ;
: ndb-name! ( value b -- outcome )
  ndb ndb-decl swap c" name" elab-member sd-theorem dup ok? if drop ndb-once then sd-at! ;
: nd-span-item ( item -- outcome )
  nd-text dup ok? if drop nd-spans slab-2push elab-roomed else nip nip then ;
: ndb-names! ( value b -- outcome )
  ndb ndb-names swap c" names" elab-member over nd-spans elab-span-open
  ['] nd-span-item elab-array-items swap nd-spans elab-span-close ;
: ndb-count ( b -- n ) ndb ndb-names cell+ @ ;
: ndb-fit ( value b -- outcome )
  nip dup ndb-count swap ndb ndb-decl @ elab-type-pis = elab-e-unfit elab-fit ;
: ndb-index ( value b -- outcome ) nip dup ndb ndb-decl @ 0 nd-index memo! elab-roomed ;
here 0 , ' nd-binders , ' ndb-ready , ' ndb-name! , ' ndb-names! , ' ndb-fit ,
  ' ndb-index , 0 , constant ndb-form
ndb-form elab-keys-here  s" name" counted, s" names" counted, 0 0 counted,
ndb-form ' nd-clear s" binder_names" 5 elab-add-kind-at constant nd-binders-kind

: lf-names-of ( d -- b true | false ) 0 nd-index memo@ ;
: lf-names-at ( b i -- c-addr u ) swap ndb ndb-names @ + nd-spans slab-at 2@ nd-text@ ;

base !   \ the BASE this file was loaded with
