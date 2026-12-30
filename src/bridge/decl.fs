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
\ The ConstantInfos of the other kinds, as a module file holds them (Lean's
\ ConstantInfo: quotInfo 4, inductInfo 5, ctorInfo 6, recInfo 7; cinfo-kind is
\ its tag, cinfo-val its Val), field by field:
\   kind        fields                                       scalar area
\   quot 4      cval                                         kind (u8: QuotKind)
\   induct 5    cval numParams numIndices all ctors numNested isRec isUnsafe isReflexive
\   ctor 6      cval induct cidx numParams numFields         isUnsafe
\   rec 7       cval all numParams numIndices numMotives numMinors rules   k isUnsafe
\ and a RecursorRule: ctor nfields rhs. A Nat field is given as Lean holds it
\ (a scalar, or a big number); a flag as its byte. cinfo-unsafe? and
\ cinfo-partial? are Lean's ConstantInfo.isUnsafe and isPartial.
\ val-shaped? ( val kind -- flag ) tells whether val has the shape of a Val of
\ that kind (its constructor, fields and scalar bytes; each flag 0 or 1, the
\ safety below 3, the quotient kind below 4; its ConstantVal of three fields),
\ cinfo-shaped? ( cinfo -- flag ) whether cinfo is a ConstantInfo of a Val so
\ shaped, rule-shaped? and hints-shaped? the same for a rule and the hints: a
\ reader of objects it did not make asks before the field words read them
\ (bridge/module-export.fs). The fields themselves (names, lists, expressions)
\ are checked where they are read.
\
\ ind-new, ctorv-new, recv-new, rule-new and cval-new make the Vals of an inductive
\ block from their fields (bridge/inductive.fs), in the layouts above; axiom-new and
\ thm-new make an axiom's and a theorem's of a ConstantVal.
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
macro: val-cval ( val -- cval ) 0 ctor-get ;macro
: cval-name ( cval -- n ) 0 ctor-get ;
: cval-params ( cval -- list ) 1 ctor-get ;
: cval-type ( cval -- e ) 2 ctor-get ;
: val-name ( val -- n ) val-cval cval-name ;
: val-params ( val -- list ) val-cval cval-params ;
: val-type ( val -- e ) val-cval cval-type ;
4 constant info-quot  5 constant info-induct  6 constant info-ctor  7 constant info-rec
: cinfo-kind ( cinfo -- kind ) obj-tag ;
macro: cinfo-val ( cinfo -- val ) 0 ctor-get ;macro
lf-bridge-private set-current
\ Each kind's Val: its object fields and scalar bytes, axiom 0 to rec 7, and the most a
\ scalar byte may hold (a flag 1, a definition's safety 2, a quotient's kind 3).
create val-shapes 1 , 1 ,  4 , 1 ,  3 , 0 ,  3 , 1 ,  1 , 1 ,  6 , 3 ,  5 , 1 ,  7 , 2 ,
: val-objs ( kind -- n ) 2* cells val-shapes + @ ;
: val-bytes ( kind -- n ) 2* 1+ cells val-shapes + @ ;
: byte-most ( kind -- u )
  case kind-defn of 2 endof info-quot of 3 endof drop 1 0 endcase ;
\ The scalar byte i of a Val of kind.
: val-byte ( val kind i -- u ) swap val-objs cells + ctor-get-uint8 ;
: bytes-ok? ( val kind -- flag ) {: v k :}
  true k val-bytes 0 ?do v k i val-byte k byte-most > if 0= leave then loop ;
: cval-shaped? ( val -- flag ) val-cval 0 3 0 shaped? ;
\ The unsafe flag's byte: the first scalar byte of an axiom and an opaque.
: unsafe-flag ( val kind -- code ) 0 val-byte 0= 1 and ;
: defn-safety ( val -- code ) kind-defn 0 val-byte ;
: hints-code ( hints -- code height )
  dup scalar? if unbox 0 exit then 2 swap 0 ctor-get-uint32 ;
lf-bridge set-current
: val-shaped? ( val kind -- flag )
  dup 8 u< 0= if 2drop false exit then {: v k :}
  v 0 k val-objs k val-bytes shaped? 0= if false exit then
  v k bytes-ok? v cval-shaped? and ;
: cinfo-shaped? ( cinfo -- flag )
  dup obj-tag dup 8 u< 0= if 2drop false exit then {: c k :}
  c k 1 0 shaped? if c cinfo-val k val-shaped? else false then ;
\ ReducibilityHints: opaque (box 0), abbrev (box 1), regular (tag 2) of a UInt32.
: hints-shaped? ( hints -- flag ) dup scalar? if unbox 2 u< else 2 0 4 shaped? then ;
: rule-shaped? ( rule -- flag ) 0 3 0 shaped? ;
\ The value: field 1 but for an axiom or a kind past opaque; the "all" list: a
\ definition's field 3, a theorem's or opaque's 2.
: val-value ( val kind -- e | 0 )
  dup simple-kind? swap kind-axiom <> and if 1 ctor-get else drop 0 then ;
\ how ( e -- x | 0 ) asked of the type, then of the value, until one gives an x.
: val-first ( how val kind -- how x | how 0 )
  {: v k :}  v val-type over execute ?dup if exit then
  v k val-value dup if over execute then ;
: val-all ( val kind -- list | 0 )
  case kind-defn of 3 ctor-get endof kind-axiom of drop 0 endof
    drop 2 ctor-get 0 endcase ;
: val-safety ( val kind -- code )
  case kind-axiom of kind-axiom unsafe-flag endof kind-defn of defn-safety endof
    kind-opaque of kind-opaque unsafe-flag endof nip 1 swap endcase ;
\ The fields of the other kinds (borrowed).
: quot-kind ( val -- code ) info-quot 0 val-byte ;
: ind-params# ( val -- nat ) 1 ctor-get ;     : ind-indices# ( val -- nat ) 2 ctor-get ;
: ind-all ( val -- list ) 3 ctor-get ;        : ind-ctors ( val -- list ) 4 ctor-get ;
: ind-nested# ( val -- nat ) 5 ctor-get ;
: ind-rec? ( val -- flag ) info-induct 0 val-byte 0<> ;
: ind-unsafe? ( val -- flag ) info-induct 1 val-byte 0<> ;
: ind-reflexive? ( val -- flag ) info-induct 2 val-byte 0<> ;
: ctorv-induct ( val -- name ) 1 ctor-get ;   : ctorv-cidx ( val -- nat ) 2 ctor-get ;
: ctorv-params# ( val -- nat ) 3 ctor-get ;   : ctorv-fields# ( val -- nat ) 4 ctor-get ;
: ctorv-unsafe? ( val -- flag ) info-ctor 0 val-byte 0<> ;
: recv-all ( val -- list ) 1 ctor-get ;       : recv-params# ( val -- nat ) 2 ctor-get ;
: recv-indices# ( val -- nat ) 3 ctor-get ;   : recv-motives# ( val -- nat ) 4 ctor-get ;
: recv-minors# ( val -- nat ) 5 ctor-get ;    : recv-rules ( val -- list ) 6 ctor-get ;
: recv-k? ( val -- flag ) info-rec 0 val-byte 0<> ;
: recv-unsafe? ( val -- flag ) info-rec 1 val-byte 0<> ;
: rule-ctor ( rule -- name ) 0 ctor-get ;     : rule-fields# ( rule -- nat ) 1 ctor-get ;
: rule-rhs ( rule -- e ) 2 ctor-get ;
\ Lean's ConstantInfo.isUnsafe and isPartial.
: cinfo-unsafe? ( cinfo -- flag )
  dup cinfo-kind dup simple-kind? if >r cinfo-val r> val-safety 0= exit then
  case info-quot of drop false endof info-induct of cinfo-val ind-unsafe? endof
    info-ctor of cinfo-val ctorv-unsafe? endof drop cinfo-val recv-unsafe? 0 endcase ;
: cinfo-partial? ( cinfo -- flag )
  dup cinfo-kind kind-defn = if cinfo-val defn-safety 2 = else drop false then ;
: val-hints ( val kind -- code height )
  kind-defn = if 2 ctor-get hints-code else drop 0 0 then ;
: cinfo-new ( val kind -- cinfo ) over inc ctor-1 ;

\ ---- Makers beside the readers: a Val of its fields, objects consumed, a count given as
\ a cell and a flag as a flag; never unsafe, but for axiom-marked.
lf-bridge-private set-current
\ The scalar byte i of a Val of kind set to 1 or 0.
: flagged ( val flag kind i -- val )
  swap val-objs cells + {: flag off :} flag 0<> 1 and swap off u8-field! ;
lf-bridge set-current
: cval-new ( name params type -- cval ) 0 ctor-3 ;
: axiom-marked ( val unsafe? -- val ) kind-axiom 0 flagged ;
: axiom-new ( cval -- val ) 0 1 1 ctor-n  false axiom-marked ;
\ A definition of abbrev's or another hint, its "all" list, and its safety code.
: defn-new ( cval value hints all safety -- val )
  {: safety :} 0 4 1 ctor-n safety swap kind-defn val-objs cells u8-field! ;
: thm-new ( cval value all -- val ) 0 ctor-3 ;
: quotv-new ( cval kind -- val )
  swap 0 1 1 ctor-n info-quot val-objs cells u8-field! ;
: ind-new ( cval params# indices# all ctors nested# rec? reflexive? -- val )
  {: ps is all ctors nested rec? refl? :}
  ps box is box all ctors nested box 0 6 3 ctor-n  rec? info-induct 0 flagged
  false info-induct 1 flagged  refl? info-induct 2 flagged ;
: ctorv-new ( cval induct cidx params# fields# -- val )
  {: cidx ps fields :} cidx box ps box fields box 0 5 1 ctor-n
  false info-ctor 0 flagged ;
: recv-new ( cval all params# indices# motives# minors# rules k? -- val )
  {: ps is motives minors rules k? :}
  ps box is box motives box minors box rules 0 7 2 ctor-n
  k? info-rec 0 flagged  false info-rec 1 flagged ;
: rule-new ( ctor fields# rhs -- rule ) swap box swap 0 ctor-3 ;
bridge-close
base !
