\ Lean 4.35.0's declarations as objects (Lean/Declaration.lean): the field
\ words of Declaration, ConstantVal, AxiomVal, DefinitionVal, TheoremVal,
\ OpaqueVal, ReducibilityHints and DefinitionSafety, at the layout the
\ seeds' constructor records give (object fields first, then the scalar
\ area), and the ConstantInfo a declaration of one of the four simple kinds
\ becomes. The kernel bridge's add path reads them (bridge/export.fs,
\ add-decl.fs). Untrusted: a wrong field makes a different declaration,
\ which the kernel checks as it is. LeanForth-specific: Lean's objects.
\
\ Declaration (decl-kind, its constructor's tag): axiomDecl 0, defnDecl 1,
\ thmDecl 2, opaqueDecl 3 (each one object field, its Val; decl-val),
\ quotDecl 4 (box 4), mutualDefnDecl 5 (a List of DefinitionVal;
\ decl-defs), inductDecl 6. A Val's first field is its ConstantVal
\ (val-cval: name, levelParams and type: cval-name, cval-params,
\ cval-type); val-name and val-type read through it. The other fields, by
\ kind (decl-kind of the declaration the Val came from):
\   kind      fields                    scalar area
\   axiom 0   cval                      isUnsafe (u8)
\   defn 1    cval value hints all      safety (u8: 0 unsafe, 1 safe, 2 partial)
\   thm 2     cval value all            -
\   opaque 3  cval value all            isUnsafe (u8)
\ val-value ( val kind -- e | 0 ) and val-all ( val kind -- list | 0 ) give
\ 0 for an axiom; val-safety ( val kind -- code ) gives Lean's
\ DefinitionSafety code for every kind (an axiom's or opaque's isUnsafe as
\ unsafe or safe, a theorem's safe), as environment.cpp reads it
\ (is_unsafe); val-hints ( val kind -- code height ) the
\ ReducibilityHints: 0 opaque, 1 abbrev (box 0 and box 1), 2 regular with
\ its UInt32 height (a constructor of tag 2), opaque 0 for every kind but
\ a definition (declaration.h's get_hints). simple-kind? ( kind -- flag )
\ is true for the four kinds of one Val. Every word borrows its argument
\ and gives a borrowed field.
\ cinfo-new ( val kind -- cinfo ) the ConstantInfo of a simple kind, the
\ Val itself counted once more inside it (Lean's ConstantInfo axiomInfo 0,
\ defnInfo 1, thmInfo 2, opaqueInfo 3 share those tags: the very object the
\ kernel checked is the one Lean's map holds).
\
\ Example: a declaration's name and kind.
\   decl decl-kind dup simple-kind? if decl decl-val val-name then
\
\ State: none. Requires src/rt.

base @ decimal
require ./expr.fs

bridge-open
lf-bridge set-current
0 constant kind-axiom   1 constant kind-defn   2 constant kind-thm
3 constant kind-opaque
4 constant kind-quot    5 constant kind-mutual 6 constant kind-induct
: decl-kind ( decl -- kind ) obj-tag ;
: simple-kind? ( kind -- flag ) kind-axiom kind-opaque 1+ within ;
: decl-val ( decl -- val ) 0 ctor-get ;
: decl-defs ( decl -- list ) 0 ctor-get ;
: val-cval ( val -- cval ) 0 ctor-get ;
: cval-name ( cval -- n ) 0 ctor-get ;
: cval-params ( cval -- list ) 1 ctor-get ;
: cval-type ( cval -- e ) 2 ctor-get ;
: val-name ( val -- n ) val-cval cval-name ;
: val-params ( val -- list ) val-cval cval-params ;
: val-type ( val -- e ) val-cval cval-type ;
lf-bridge-private set-current
\ The unsafe flag's byte: after the object fields of an axiom (1) and an opaque (3).
: unsafe-flag ( val nobjs -- code ) cells ctor-get-uint8 0= 1 and ;
: defn-safety ( val -- code ) 4 cells ctor-get-uint8 ;
: hints-code ( hints -- code height )
  dup scalar? if unbox 0 exit then 2 swap 0 ctor-get-uint32 ;
lf-bridge set-current
\ The value: field 1 but for an axiom; the "all" list: a definition's field 3, a
\ theorem's or opaque's 2.
: val-value ( val kind -- e | 0 ) kind-axiom = if drop 0 else 1 ctor-get then ;
: val-all ( val kind -- list | 0 )
  case kind-defn of 3 ctor-get endof kind-axiom of drop 0 endof
    drop 2 ctor-get 0 endcase ;
: val-safety ( val kind -- code )
  case kind-axiom of 1 unsafe-flag endof kind-defn of defn-safety endof
    kind-opaque of 3 unsafe-flag endof nip 1 swap endcase ;
: val-hints ( val kind -- code height )
  kind-defn = if 2 ctor-get hints-code else drop 0 0 then ;
: cinfo-new ( val kind -- cinfo ) over inc ctor-1 ;
bridge-close
base !
