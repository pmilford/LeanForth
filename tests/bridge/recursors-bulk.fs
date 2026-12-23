\ The bulk measure of src/bridge/inductive.fs (docs/development/BRIDGE.md, "Building
\ recursors"): every safe inductive block of a Lean module and all it imports, read from
\ its module files (bridge/module-export.fs), rebuilt from its types and constructors
\ alone and compared with the InductiveVals, ConstructorVals and RecursorVals of the
\ files: every field, terms by Lean's Expr.equal (binder names and kinds too).
\   LF_LEAN_LIB=<toolchain>/lib/lean gforth -r 64M -d 32M -l 32M tests/bridge/recursors-bulk.fs
\ reads Init (LF_BULK_MODULE names another module). The answer the kernel would give to
\ ib-build's one question is read from the file's own recursor, and counted. Each type's
\ casesOn (bridge/cases-on.fs) is compared the same way, but for those that Lean builds
\ from projections instead (mkCasesOnViaProjs?), whose value applies no recursor.
include support.fs
require ../../src/bridge/inductive.fs
require ../../src/bridge/cases-on.fs
require ../../src/bridge/module-export.fs
bridge-open bridge-bind
lf-rt-hooks order+
: user-error ( s -- e ) 18 ctor-1 ;   \ IO.Error.userError, as src/cli/olean.fs links it
' user-error is mk-io-user-error

: env-or ( c-addr u c-addr' u' -- c-addr'' u'' )
  2swap getenv dup if 2swap then 2drop ;
: module$ ( -- c-addr u ) s" LF_BULK_MODULE" s" Init" env-or ;
: no-sink ( c-addr u -- outcome ) 2drop outcome-ok ;
s" LF_LEAN_LIB" getenv nip 0= [if] .( LF_LEAN_LIB is not set) cr 1 (bye) [then]
module$ s" LF_LEAN_LIB" getenv ' no-sink mx-run outcome-ok <> [if]
  .( the modules did not read: ) mx-reason string-text type cr 1 (bye) [then]

: look ( name -- cinfo | 0 ) const@ 0= if 0 then ;
: val-of ( name -- val ) look cinfo-val ;
: rec-of ( name -- val ) counted s" rec" nm. val-of ;
variable blocks  variable equal  variable nested  variable recs  variable rules
variable asks  variable gaps

\ ---- The declaration of a block, from its InductiveVals.
: ctor-of ( name -- ctor ) dup counted swap val-of val-type counted 0 ctor-2 ;
: type-of ( name -- ind-type )
  dup counted swap val-of dup val-type counted swap ind-ctors ['] ctor-of mapped 0 ctor-3 ;
: decl-of ( val -- decl )
  dup val-params counted over ind-params# rot ind-all ['] type-of mapped
  kind-induct 3 1 ctor-n 0 swap 3 cells u8-field! ;

\ ---- Vals compared field by field, by a letter a field: c ConstantVal, n Nat, a Name,
\ l List of names, r List of rules; then the scalar bytes.
: names= ( l l' -- flag ) ['] name= lists= ;
: terms= ( e e' -- flag ) expr-equal 0<> ;
: cval= ( c c' -- flag )
  2dup ['] cval-name 2each name= >r 2dup ['] cval-params 2each names= >r
  ['] cval-type 2each terms= r> r> and and ;
: rule= ( r r' -- flag )
  2dup ['] rule-ctor 2each name= >r 2dup ['] rule-fields# 2each = >r
  ['] rule-rhs 2each terms= r> r> and and ;
: field= ( x x' letter -- flag )
  case [char] c of cval= endof  [char] n of = endof  [char] a of name= endof
    [char] l of names= endof  >r ['] rule= lists= r> endcase ;
: layout ( kind -- c-addr u )
  case info-induct of s" cnnlln" endof  info-ctor of s" cannn" endof
    drop s" clnnnnr" 0 endcase ;
: fields= ( v v' kind -- flag ) layout {: v w a u :}
  true u 0 ?do v i ctor-get w i ctor-get a i + c@ field= and loop ;
: bytes= ( v v' kind -- flag ) {: v w k :}
  true k val-bytes 0 ?do v k i val-byte w k i val-byte = and loop ;
: val= ( v v' kind -- flag ) 3dup fields= >r bytes= r> and ;
\ Every Val of ours is the file's of its name.
: found= ( flag kind val -- flag' kind )
  dup val-name val-of 2 pick val= rot and swap ;
: all= ( array kind -- flag ) true swap rot ['] found= array-each drop ;

: .name ( name -- ) s" " msg-new swap msg-name+ string-text type ;
\ ---- A type's casesOn: its type, value, and universe parameters.
variable cases  variable cases-equal
: cases-of ( name -- cinfo | 0 ) counted s" casesOn" nm. look ;
: by-rec? ( val -- flag )   \ its value applies a recursor
  1 ctor-get begin dup expr-kind k-lam = while binding-body repeat
  get-app-fn dup expr-kind k-const =
  if const-name dup scalar? 0= if name-last string-text s" rec" compare 0= exit then then
  drop false ;
: cases-same? ( val file-val -- flag )
  >r lx-start dup val-name rec-of cases-on lx-free  dup decl-val r>
  2dup ['] val-cval 2each cval= >r  [: 1 ctor-get ;] 2each terms= r> and  swap dec ;
: cases-compared ( name -- )
  dup cases-of ?dup 0= if drop exit then cinfo-val
  dup by-rec? 0= if 2drop exit then  1 cases +!  over val-of swap cases-same?
  if 1 cases-equal +! drop else ." casesOn differs: " .name cr then ;
\ ---- One block.
variable first-type
: answer ( types ctors -- large? )
  1 asks +! 2drop first-type @ dup val-name rec-of val-params list-length
  swap val-params list-length > ;
: rules+ ( val -- ) 1 recs +! recv-rules list-length rules +! ;
: rebuilt ( val -- )
  dup first-type ! decl-of dup ['] look ['] answer ib-build
  if ib-types info-induct all= ib-ctors info-ctor all= and ib-recs info-rec all= and
    if 1 equal +! else ." differs: " first-type @ val-name .name cr then
    ib-recs ['] rules+ array-each
  else 1 gaps +! ." gap: " ib-at .name cr then ib-free dec ;
: block? ( cinfo -- flag )
  dup cinfo-kind info-induct = over cinfo-unsafe? 0= and
  if cinfo-val dup val-name swap ind-all hd name= else drop false then ;
: counted-block ( cinfo -- )
  dup block? 0= if drop exit then cinfo-val
  1 blocks +!  dup ind-all ['] cases-compared list-each  dup ind-nested# unbox if 1 nested +! then rebuilt ;
: each-block ( -- ) mp mp-datas @ [: md-constants ['] counted-block array-each ;] array-each ;
utime each-block utime 2swap d- drop
.( blocks ) blocks ? .( equal ) equal ? .( gaps ) gaps ? .( nested ) nested ?
.( recursors ) recs ? .( rules ) rules ? .( asked ) asks ? .( casesOn ) cases ? .( equal ) cases-equal ? .( microseconds ) . cr
blocks @ equal @ <> blocks @ 0= or cases @ cases-equal @ <> or 1 and (bye)
bye
