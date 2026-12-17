\ Dot notation (converter batch 1e; docs/user/CONVERT.md): x.f, h.1,
\ (e).f, (e).2 and their applications as Lean elaborates them
\ (Lean/Elab/App.lean, elabAppLValsAux): the constant C heading the type
\ of the term (resolveLValLoop, cv-term-head below), then the function
\ the field names (resolveLValAux, cv-member): for .k the projection of
\ C's field k, for .f C's own field f (projFn), else the constant C.f as
\ Lean's resolveGlobalName finds it outside every namespace (findMethod?);
\ the term goes at the place of the function's first explicit binder of
\ type C (addLValArg; convert.fs's cv-member-call), where a projection's
\ self is. Where the rule needs what the text and the library's data do
\ not give, the theorem stops, nothing guessed: a type the text does not
\ show (the elaborator's, not the converter's), a class's field, a field
\ f no own field of a structure that has a parent (Lean's findField?
\ goes on through the parent's fields), data that does not say the
\ fields or the parents (none, or older than format 4.5), the theorem
\ itself (Lean's local recursive call), no constant C.f (Lean unfolds C
\ or searches C's parents then).
\ The library answers through cv-proj ( t-addr t-u k -- c-addr u kind )
\ (cli/leanforth-convert.fs; the tests set their own): field k (from 0)
\ of the structure t, its projection's name (in cv-names, not kept) and
\ its kind, cv-field-one with cv-field-class for a class's,
\ cv-field-subobject for a parent's subobject (the field toB) and
\ cv-field-unknown when the data cannot say whether it is one; 0 0 0 past
\ the fields and for a type that is no structure; 0 0 cv-field-unknown
\ without data for a type that may be one. Untrusted, like convert.fs; recursion: the
\ host's, over the term, as convert.fs's.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/bytes.fs
require ../lib/decimal.fs
require ./convert.fs

1 constant cv-field-one   2 constant cv-field-class
4 constant cv-field-subobject   8 constant cv-field-unknown
defer cv-proj ( t-addr t-u k -- c-addr u kind )
begin-structure /cvm
  2 cells +field cvm-type   2 cells +field cvm-sought   \ the type's head, the field
  field: cvm-k   field: cvm-kinds   field: cvm-n          \ a field, those seen; a count
end-structure
/cvm context-record: cvm

\ ---- The function a field names (resolveLValAux): .k, then .f.
: cv-has? ( kind bit -- flag ) and 0<> ;
: cv-undescribed ( -- )
  c" dot notation on a type the elaboration data does not describe" cv-stop-here ;
: cv-classy ( kind -- ) cv-field-class cv-has?
  if c" dot notation on a class's field" cv-stop-here then ;
: cv-no-field ( kind -- ) cv-field-unknown cv-has? if cv-undescribed then
  c" dot notation .N on no field of a structure" cv-stop-here ;
: cv-field-at ( c-addr u f-addr f-u -- n-addr n-u ) \ .k: field k, from 1
  cv-number 2drop 1- cv-proj dup cv-field-one cv-has? 0= if cv-no-field then
  cv-classy cv-keep ;
\ The fields of cvm's type in turn, from cvm-k: the one named cvm's
\ field, else 0 0 and the kind past them; cvm-kinds the kinds of those
\ passed. A structure's fields have distinct names, its own and its
\ parents' (Lean's structure command refuses another), so the first is it.
: cv-sought? ( c-addr u -- flag ) dotted-last cvm cvm-sought 2@ compare 0= ;
: cv-field ( -- c-addr u kind ) cvm cvm-type 2@ cvm cvm-k @ cv-proj ;
: cv-passed ( kind -- ) cvm cvm-kinds @ or cvm cvm-kinds ! 1 cvm cvm-k +! ;
: cv-own-field ( -- c-addr u kind )
  0 cvm cvm-k ! 0 cvm cvm-kinds !
  begin cv-field dup cv-field-one cv-has? while
    >r 2dup cv-sought? if r> exit then 2drop r> cv-passed repeat ;
\ f no own field: Lean's findField? goes on through the parents' fields.
: cv-parents-known ( kinds -- kinds ) dup cv-field-unknown cv-has? if
  c" dot notation on a structure whose parents the data does not give" cv-stop-here then ;
: cv-parents ( -- ) cvm cvm-kinds @ cv-parents-known cv-field-subobject cv-has?
  if c" dot notation on a structure with a parent" cv-stop-here then ;
: cv-by-field ( c-addr u f-addr f-u -- n-addr n-u true | false ) \ projFn
  cvm cvm-sought 2! cvm cvm-type 2! cv-own-field dup cv-field-one cv-has?
  if cv-classy cv-keep true exit then
  cv-field-unknown cv-has? if cv-undescribed then 2drop cv-parents false ;
\ findMethod?: C.f by resolveGlobalName outside every namespace; the
\ theorem's own name is Lean's local recursive call.
: cv-itself? ( c-addr u -- flag ) cv cv-full 2@ compare 0= ;
: cv-method ( c-addr u f-addr f-u -- n-addr n-u )
  cv-join cv-keep 2dup cv-itself?
  if c" dot notation naming the theorem itself" cv-stop-here then 0 0 cv-resolve-in 0=
  if c" dot notation naming no constant of the type's namespace" cv-stop-here then ;
: cv-member-named ( c-addr u f-addr f-u -- n-addr n-u ) \ cv-by-field kept C and f in cvm
  cv-by-field 0= if cvm cvm-type 2@ cvm cvm-sought 2@ cv-method then ;
:noname ( c-addr u f-addr f-u -- n-addr n-u )
  2dup decimal-digits? if cv-field-at else cv-member-named then ; is cv-member

\ ---- The head constant of a term's type where the text shows it
\ (resolveLValLoop: the type inferred, whnfCore and its leading implicit
\ binders consumed): a local's type as written or its have's value
\ (convert.fs's cv-local-head), a constant or dot notation applied to as
\ many explicit arguments as it takes (the head of its type's
\ conclusion), a parenthesis, an ascription's type. Kept.
defer cv-term-head ( stx -- c-addr u true | false )
: cv-keep? ( c-addr u true | false -- c-addr u true | false ) dup if >r cv-keep r> then ;
: cv-takes? ( c-addr u n -- c-addr u flag )
  >r 2dup cv-arity if r> = else r> drop false then ;
: cv-applied-head ( c-addr u n -- c-addr' u' true | false )
  cv-takes? if cv-result cv-keep? else 2drop false then ;
: cv-count ( -- n ) cvm cvm-n @ ;
\ x applied to cvm's count of arguments: its type for none; x.f: x one
\ more argument of the function f names.
: cv-local-term ( r-addr r-u i -- c-addr u true | false )
  over if cv-dot-head 2swap cv-one-field cv-member cv-count 1+ cv-applied-head exit
  then nip nip cv-count if drop false exit then cv-local-head cv-keep? ;
: cv-ident-term ( ident n -- c-addr u true | false )
  cvm cvm-n ! dup cv cv-here ! cv-head-local if cv-local-term exit then
  cv cv-here @ cv-text cv-global cv-count cv-applied-head ;
\ e.f, child 0 and 2 (a fieldIdx's digits or a name): the function it calls.
: cv-proj-field ( proj -- c-addr u )
  2 stx-get dup cv-ident? 0= if 0 stx-arg then cv-text ;
: cv-proj-type ( proj -- c-addr u ) \ its stops at proj
  dup >r 0 stx-get cv-term-head r> cv cv-here ! 0=
  if c" dot notation on a term whose type the text does not show" cv-stop-here then ;
: cv-proj-fn ( proj -- c-addr u )
  dup cv-proj-type rot cv-proj-field cv-one-field cv-member ;
: cv-app-term ( app -- c-addr u true | false )
  dup 1 stx-get cv-parts swap 0 stx-get dup cv-ident? if swap cv-ident-term exit then
  dup s" Lean.Parser.Term.proj" cv-kind? if cv-proj-fn rot 1+ cv-applied-head exit then
  2drop false ;
: cv-ascribed ( stx -- c-addr u true | false ) \ (e : T): T's; (e :): e's
  dup 3 stx-get cv-opt ?dup if nip cv-type-head cv-keep? exit then
  1 stx-get cv-term-head ;
\ The term's type head, by its kind (convert.fs's kind: and cv-term-heads);
\ none for another.
' cv-app-term cv-term-heads kind: Lean.Parser.Term.app
:noname ( proj -- c-addr u true | false ) cv-proj-fn 1 cv-applied-head ;
  cv-term-heads kind: Lean.Parser.Term.proj
:noname ( paren -- c-addr u true | false ) 1 stx-get cv-term-head ;
  cv-term-heads kind: Lean.Parser.Term.paren
' cv-ascribed cv-term-heads kind: Lean.Parser.Term.typeAscription
:noname ( stx -- c-addr u true | false )
  dup cv-ident? if 0 cv-ident-term exit then
  dup cv-kind-text cv-term-heads cv-kind-row ?dup if execute else drop false then ;
is cv-term-head

\ ---- e.f written: e at its place in the frame (an application's
\ function, convert.fs's cv-app-head), or in a frame of its own.
:noname ( proj -- )
  dup cv cv-here ! dup cv-proj-field cv-one-field rot dup 0 stx-get swap
  cv-proj-type cv-member-call ; is cv-proj-call
:noname ( proj -- ) ['] cv-proj-call cv-framed ; writer: proj

base !   \ the BASE this file was loaded with
