\ What a LeanForth text asks of Lean's environment (docs/design/LEANFORTH_TEXT.md,
\ sections 3 and 4): how many values a library name takes, and how tightly a sign binds.
\ Untrusted, as src/text/read.fs: a wrong answer makes a wrong command, which Lean reads
\ and the kernel checks.
\
\   asking ( pmctx xt -- )      xt ( -- ) with the environment, options, namespace and
\       opened namespaces of a ParserModuleContext (borrowed): takes-of and sign-of ask
\       those
\   explicit-arguments ( type -- n )  the explicit arguments that a type shows (borrowed):
\       its foralls as written, a definition not unfolded, optional and `by` ones left out
\   tagged? ( x tag -- flag )  whether x is an object (no scalar) of that constructor
\
\ A name is found as Lean finds one (Lean.ResolveName.resolveGlobalName: the namespace,
\ the opened ones, private names); one that Lean would read as a constant and fields of
\ its value, x.y of x, is unknown here. A sign is a notation of the grammar in force
\ (scoped and local ones too), whose node is named term_SIGN_ and whose descriptor Lean
\ evaluates. Where two have the sign, parentheses serve for both: the least level, and the
\ most each side asks. The signs of Lean's own source are rows.fs's.
\
\ Example (the seeds of Lean loaded and bound; tests/text/lean.fs):
\   pmctx [: s" Nat.le_add_left" takes-of . ;] asking   \ prints 2
\
\ State: one record in the task's context, ak, during asking: so one question at a time
\ within a context, and `sign-of` is not re-entrant there. Lean's own exceptions pass
\ through as its runtime throws them.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./rows.fs
require ../rt/interp.fs
require ../bridge/decl.fs
require ../bridge/closure.fs

bridge-open
import: name-of-text String.toName ( s -- name )
import: name-joined Lean.Name.append ( n1 n2 -- n )
import: names-meant Lean.ResolveName.resolveGlobalName ( env opts ns opens name -- list )
import: namespaces-meant Lean.ResolveName.resolveNamespace ( env ns opens name -- list )
import: constant-found Lean.Environment.find? ( env name u8 -- option )
import: pattern-function? Lean.hasMatchPatternAttribute ( env name -- u8 )
import: reserved-name? Lean.isReservedName ( env name -- u8 )
import: syntax-kinds Lean.Parser.getSyntaxNodeKinds ( env -- list )
import: token-table Lean.Parser.getTokenTable ( env -- trie )
import: token-found Lean.Data.Trie.find?._redArg ( trie s -- option )
text-open
lf-text set-current
\ Whether a value of Lean's is an object of that constructor.
: tagged? ( x tag -- flag ) over scalar? if 2drop false else swap obj-tag = then ;
lf-text-private set-current
begin-structure /asked
  field: ak-context      \ the ParserModuleContext (borrowed), or 0
  field: ak-level        \ the sign asked for: what the notations found so far need
  field: ak-left
  field: ak-right
  field: ak-all          \ true: notations count too whose namespace is not open
end-structure
/asked context-record: ak
: asked ( i -- x ) ak ak-context @ swap ctor-get ;   \ a field of the context, borrowed
: asked-env ( -- env ) 0 asked ;
: asked-options ( -- opts ) 1 asked ;

\ ---- The namespaces that `open A in` and `open-scoped[ A ] in` open for this command.
\ Lean opens them as it reads on, before it runs any of it, so its tables do not have them
\ yet. The signs of both are open behind it, the names of the first alone: only these help
\ to find the next namespace (Lean.Parser.Extension, withNamespaces).
: also-open ( opens namespace -- opens' ) counted 0 box 0 ctor-2 swap list-cons ;
: all-open ( opens namespaces -- opens' ) ['] also-open list-each ;
: named-spaces ( opens c-addr u -- list )   \ opens borrowed, the list owned
  mk-string name-of-text {: opens name :}
  asked-env counted 2 asked counted opens counted name namespaces-meant ;
: opening+ ( signs names a-addr -- signs' names' )
  {: signs names o :}  names o og-name 2@ named-spaces {: found :}
  signs found all-open  names o og-names @ if found all-open then  found dec ;
: openings ( -- signs names )   \ owned: those open for signs, and for names
  0 box 3 asked counted  ['] opening+ rd rd-openings slab-each ;
: opens-now ( -- names ) openings swap dec ;   \ owned

\ ---- A name's explicit arguments.
\ (T := v and T := by t are written by Lean when they are left out.)
: left-out-mark? ( name -- flag )
  dup s" optParam" last-part? swap s" autoParam" last-part? or ;
: left-out? ( domain -- flag )
  peeled-spine drop
  dup expr-kind k-const = if const-name left-out-mark? else drop false then ;
\ (They end at the first one that is left out: a value in its place would be given to it.)
: argument-counted ( n open? forall -- n' open?' )
  dup binding-info if drop exit then
  binding-domain left-out? if drop false else tuck 1 and + swap then ;
lf-text set-current
: explicit-arguments ( type -- n ) ['] argument-counted foralls-counted ;
lf-text-private set-current
\ Lean finds half.induct and half.eq_1 by name before it makes them, at their first use.
\ A text must read the same before and after it: such a name takes 0 values always.
: found-constant ( name -- cinfo | 0 )   \ name borrowed, cinfo owned
  counted asked-env counted swap 0 constant-found option-take ;
: count-of ( name -- n )
  dup asked-env counted swap counted reserved-name? if drop 0 exit then
  found-constant dup 0= if exit then  dup cinfo-val val-type explicit-arguments swap dec ;
: joined ( n1 n2 -- n )   \ of two meanings of a name
  over takes-unknown = if nip exit then  2dup = if drop else 2drop takes-two then ;
: meaning ( n pair -- n' )   \ (name, fields): fields are no part of a library name
  dup tl scalar? if hd count-of joined else drop then ;
: text-name ( c-addr u -- name ) mk-string name-of-text ;   \ owned, as the next two
: namespace-now ( -- name ) 2 asked counted ;
: in-namespace ( name -- name' ) namespace-now swap name-joined ;   \ N.x of x
: name-meant ( name space -- list )   \ both owned
  2>r asked-env counted asked-options r> opens-now r> names-meant ;
: meanings ( c-addr u -- list ) text-name namespace-now name-meant ;
:noname ( c-addr u -- n )
  meanings takes-unknown over ['] meaning list-each swap dec ; is takes-of
\ Whether an explicit argument of a name has a value of its own, (k : Nat := 5).
: optional-one? ( forall -- flag )
  dup binding-info 0= if binding-domain left-out? else drop false then ;
: any-optional? ( name -- flag )
  found-constant dup 0= if exit then
  dup cinfo-val val-type false swap [: optional-one? or ;] foralls-each  swap dec ;
: or-meaning ( flag pair xt -- flag' )   \ of a constant, no field of one
  {: xt :}  dup tl scalar? if hd xt execute or else drop then ;
: optional-meaning ( flag pair -- flag' ) ['] any-optional? or-meaning ;
:noname ( c-addr u -- flag )
  name-part  2dup variable? if 2drop false exit then
  meanings false over ['] optional-meaning list-each swap dec ; is leaves-out?

\ Whether Lean keeps the name in a pattern, and makes no variable of it.
: constructor? ( name -- flag )
  found-constant dup 0= if exit then  dup cinfo-kind info-ctor = swap dec ;
: in-patterns? ( name -- flag )
  dup constructor? if drop true exit then
  asked-env counted swap counted pattern-function? 0<> ;
\ Lean reads `def A.f` in the namespace A, where the constructor A.nil is nil
\ (Lean.Elab.Command.expandNamespacedDeclaration).
: own-space ( -- name )   \ owned
  rd rd-name 2@ dotted-parent dup if
    text-name in-namespace
  else 2drop namespace-now then ;
: pattern-meaning ( flag pair -- flag' ) ['] in-patterns? or-meaning ;
:noname ( c-addr u -- flag )
  2dup token-now? if 2drop false exit then   \ ℕ is a sign of Lean's, no name
  2dup variable? if 2drop true exit then
  text-name own-space name-meant
  false over ['] pattern-meaning list-each swap dec 0= ; is pattern-variable?

\ ---- How a sign binds.
\ The parts of a ParserDescr: how Lean's constructors number them.
2 constant descr-binary   4 constant descr-trailing   7 constant descr-cat
0 constant descr-const   1 constant descr-unary
8 constant descr-parser  9 constant descr-named
3 constant descr-node    5 constant descr-symbol
: descr-value ( name -- descr | 0 )   \ evaluated by Lean, owned; 0 when it cannot be
  asked-env asked-options rot eval-const
  dup obj-tag if 0 take-field else dec 0 then ;
\ The level at which a descriptor reads its last term; 0 also when it ends otherwise.
: last-part ( descr -- descr' )
  begin dup scalar? 0= while dup obj-tag descr-binary = while 2 ctor-get repeat then ;
: last-level ( descr -- n | -1 )
  last-part dup scalar? if drop -1 exit then
  dup obj-tag descr-cat = if 1 ctor-get unbox else drop -1 then ;
\ The notation needs no more than these: the least level, the most of a side.
: infix-noted ( descr -- )
  dup 3 ctor-get last-level dup 0< if 2drop exit then ak ak-right max!
  dup 1 ctor-get unbox ak ak-level min!  2 ctor-get unbox ak ak-left max! ;
: trailing? ( descr -- flag ) descr-trailing tagged? ;
: notation-noted ( name -- )
  descr-value ?dup 0= if exit then  dup trailing? if dup infix-noted then dec ;
\ term_SIGN_, or with _1 and so on when that name was taken.
: counted-up? ( c-addr u -- flag )
  dup 0= if 2drop true exit then
  2dup s" _" string-prefix? if 1 /string decimal-digits? else 2drop false then ;
: behind ( c-addr u prefix-addr prefix-u -- c-addr' u' true | false )
  {: a u p n :}  a u p n string-prefix? if a u n /string true else false then ;
: kind-of? ( c-addr u sign-addr sign-u -- flag )
  2>r s" term_" behind 0= if 2r> 2drop false exit then
  2r> behind 0= if false exit then
  s" _" behind if counted-up? else false then ;
\ (The empty name has no last part, nor has a number one that is text.)
: ends-in-text? ( name -- flag ) dup scalar? if drop false else name-str? then ;
: names-sign? ( sign-addr sign-u name -- flag )
  dup ends-in-text? 0= if drop 2drop false exit then
  name-last string-text 2swap kind-of? ;
\ Lean lists the scoped notations of every import, open or not. One in an open namespace
\ goes before the others: X ≫ Y of an unopened one binds otherwise.
defer scope-open? ( name -- flag )   \ cli/lean-tables.fs
' 0<> is scope-open?
: opens-it? ( name decl -- name flag )
  dup obj-tag if drop false else 0 ctor-get over name= then ;
: opened-before? ( name -- flag )   \ for this command, by an `in` before it
  rd rd-openings slab-count 0= if drop false exit then
  openings dec {: signs :}  signs ['] opens-it? list-first nip 0<>  signs dec ;
: counts? ( name -- flag )
  ak ak-all @ if drop true exit then
  name-pre dup scalar? if drop true exit then
  dup private? if drop true exit then
  dup scope-open? if drop true else opened-before? then ;
\ xt ( i*x kinds -- j*x true | i*x false ) with the open ones, and then with all.
: open-first ( i*x xt -- j*x true | i*x false )
  asked-env counted syntax-kinds {: xt kinds :}
  ak ak-all off  kinds xt execute dup 0= if drop ak ak-all on  kinds xt execute then
  kinds dec ;
: kind-tried ( c-addr u name -- c-addr u )
  3dup names-sign? if dup counts? if notation-noted exit then then drop ;
: notations-in ( c-addr u kinds -- c-addr u flag )
  ['] kind-tried list-each  ak ak-level @ max-n <> ;
: notations-asked ( c-addr u -- )
  max-n ak ak-level !  0 ak ak-left !  0 ak ak-right !
  ['] notations-in open-first drop 2drop ;
:noname ( c-addr u -- level left right true | false )
  2dup sign-row? if 2>r >r 2drop r> 2r> true exit then
  notations-asked  ak ak-level @ dup max-n = if drop false exit then
  ak ak-left @ ak ak-right @ true ; is sign-of

\ The signs that Lean's own form of a kind has: a parser made by hand can give its node to
\ another sign, 5 + 3 to term_-_.
6 constant descr-soft         12 constant descr-unicode
10 constant descr-separated   11 constant descr-separated1
: descr-parts ( tag -- from to )   \ the fields of a descriptor that are descriptors
  case descr-unary of 1 2 endof  descr-binary of 1 3 endof  descr-trailing of 3 4 endof
    descr-node of 2 3 endof  descr-named of 2 3 endof
    descr-separated of 0 1 endof  descr-separated1 of 0 1 endof  0 0 rot endcase ;
: descr-signs# ( descr -- n )   \ how many texts it is itself
  obj-tag dup descr-unicode = if drop 2 exit then
  dup descr-symbol = swap descr-soft = or 1 and ;
: itself-sign? ( c-addr u descr -- flag )
  {: a u d :}  d descr-signs# 0 ?do
    d i ctor-get string-text lfa-trim a u compare 0= if true unloop exit then loop false ;
: says-sign? ( c-addr u descr -- flag ) recursive
  dup scalar? if drop 2drop false exit then
  3dup itself-sign? if drop 2drop true exit then
  {: a u d :}  d obj-tag descr-parts swap ?do
    a u d i ctor-get says-sign? if true unloop exit then loop false ;
\ Lean evaluates any constant: only one of that type is a descriptor.
: descriptor? ( name -- flag )
  counted asked-env counted swap 0 constant-found option-take  dup 0= if exit then
  dup cinfo-val val-type dup expr-kind k-const = if
    const-name dup s" ParserDescr" last-part? swap s" TrailingParserDescr" last-part? or
  else drop false then  swap dec ;
\ A form without a descriptor is of Lean's own source. Its sign has a row in rows.fs, or
\ is its name, `open`; `intro | p => ..` alone has neither. All of them stand in
\ tests/text/undescribed.txt.
: row-of-form? ( kind entry -- kind flag )
  over swap name-entry-data 3 cells + count last-part? ;
: named-as-sign? ( c-addr u kind -- flag )
  sign-rows ['] row-of-form? name-table-seek 0<> {: a u kind row? :}
  a u sign-rows name-table-find ?dup if kind swap row-of-form? nip exit then
  kind s" introMatch" last-part? if a u s" intro" lfa-token= exit then
  kind a u last-part?  row? 0= and ;
lf-text set-current
: form-sign? ( c-addr u kind -- flag )   \ is it a sign of that form (in `asking`)
  dup descriptor? 0= if named-as-sign? exit then
  descr-value dup 0= if nip nip exit then
  {: descr :}  descr says-sign?  descr dec ;
lf-text-private set-current

\ ---- How another notation binds: ‖_‖, -_, ⁻¹.
\ Each operand's level, in order. A part that is neither sign nor operand (a list, another
\ parser) makes the notation none of these.
\ The parsers of Lean's libraries for the variable of ⨆ i ∈ s, f i.
: parser-name ( descr -- name|0 )   \ of a parser with a name; 0 for another part
  dup scalar? if drop 0 exit then  dup obj-tag
  dup descr-parser = over descr-node = or if drop 0 ctor-get exit then
  descr-named = if 1 ctor-get else drop 0 then ;
: variables? ( descr -- flag )
  parser-name dup 0= if exit then
  dup s" extBinders" last-part?  over s" bigOpBinders" last-part? or
  swap s" explicitBinders" last-part? or ;
\ A part that need not be there has no place in a word: ∑ i ∈ s with p i, f i.
: optional? ( descr -- flag ) 0 ctor-get s" optional" last-part? ;
defer operands+ ( descr -- flag )
: holds-mark? ( c-addr u -- flag )
  bounds ?do i c@ tight u> 0= if true unloop exit then loop  false ;
\ ] and ! with no blank between them, of l[0]!, are one sign.
: ends-tight? ( c-addr u -- flag )   \ rd-signs ends with a sign and the mark `tight`
  dup 2 < if 2drop false exit then  + 2 - dup c@ tight > swap 1+ c@ tight = and ;
: sign-joined ( -- ) rd rd-signs slab-data ends-tight? if rd rd-signs slab-drop then ;
\ A sign, without the blanks that Lean's printer puts around it; not one with the byte
\ of a mark.
: sign-read ( descr -- flag )
  0 ctor-get string-text lfa-trim
  2dup holds-mark? if 2drop false else sign-joined sign+ true then ;
\ A part without a text of its own: a rule for the printer, or that no blank stands here.
: silent-read ( descr -- )
  0 ctor-get s" noWs" last-part? if s\" \x02" sign+ then ;
: sign-only? ( descr -- flag )   \ a sign is read
  dup scalar? if drop true exit then
  dup descr-symbol tagged? if sign-read exit then
  dup descr-const tagged? dup if swap silent-read else nip then ;
: both-operands+ ( descr -- flag )
  dup 1 ctor-get operands+ if 2 ctor-get operands+ else drop false then ;
: unary-operands+ ( descr -- flag )
  dup optional? if drop true else 1 ctor-get operands+ then ;
:noname ( descr -- flag )
  dup sign-only? if drop true exit then  dup variables? if drop slot+ true exit then
  dup obj-tag  dup descr-cat = if drop 1 ctor-get unbox level+ true exit then
  dup descr-unary = if drop unary-operands+ exit then
  descr-binary = if both-operands+ else drop false then ; is operands+
: leading-levels ( descr -- level flag )
  dup 1 ctor-get unbox  swap 2 ctor-get operands+ ;
: trailing-levels ( descr -- level flag )
  dup 1 ctor-get unbox  over 2 ctor-get unbox level+  swap 3 ctor-get operands+ ;
: notation-levels ( descr -- level true | false )
  dup scalar? if drop false exit then
  dup obj-tag descr-node = if leading-levels else
  dup trailing? if trailing-levels else drop 0 false then then
  dup 0= if nip then ;
: no-operand? ( c-addr u -- flag ) s" _" search nip nip 0= ;
\ Lean writes each sign in a kind's name with a capital: term_Mod_ is the kind of a mod b.
: capital-of? ( char kind-char i kind-addr -- flag )
  {: c k i a :}  c k = if true exit then
  i if a i + 1- c@ [char] _ <> if false exit then then  c toupper k = ;
: capitals-alike? ( c-addr u kind-addr kind-u -- flag )
  {: a u k n :}  u n <> if false exit then
  u 0 ?do a i + c@ k i + c@ i k capital-of? 0= if false unloop exit then loop true ;
\ A blank before a value is a _ of its own in some kinds: MDiff f has termMDiff__.
: next-alike? ( char j kind-addr kind-u -- flag )
  {: c j k n :}  j n < if c  k j + c@  j k capital-of? else false then ;
: hole-skipped ( char j kind-addr kind-u -- j' )   \ behind a _ of the word one more goes
  {: c j k n :}  c [char] _ =  j n < and if k j + c@ [char] _ = else false then
  if j 1+ else j then ;
: with-blanks-alike? ( c-addr u kind-addr kind-u -- flag )
  0 {: k n j :}  bounds ?do
    i c@ j k n next-alike? 0= if false unloop exit then
    i c@ j 1+ k n hole-skipped to j loop  j n = ;
: kinds-alike? ( c-addr u kind-addr kind-u -- flag )
  {: a u k n :}  a u k n capitals-alike?
  if true else u n < if a u k n with-blanks-alike? else false then then ;
\ Lean numbers a second notation with the signs of another: termConst_1.
: without-number ( c-addr u -- c-addr u' )
  2dup [char] _ after-last-char {: a u d n :}
  a u d n decimal-digits? if n - 1- 0 max then ;
: in-kind? ( c-addr u rest-addr rest-u -- flag )   \ the kind's name behind `term`
  {: a u k n :}  a u k n without-number kinds-alike? if true exit then
  k n s" _" behind 0= if false exit then  a u compare 0=  a u no-operand? and ;
: writes? ( c-addr u kind-addr kind-u -- flag )
  {: a u k n :}  a u k n compare 0= if true exit then
  k n s" term" behind if {: r s :} a u r s in-kind? else false then ;
: of-that-kind? ( c-addr u name -- c-addr u flag )
  {: a u name :}  a u  name ends-in-text? 0= if false exit then
  a u name name-last string-text writes? if name counts? else false then ;
\ The first notation of that kind: its name, borrowed from the list.
: kind-found ( c-addr u kinds -- name | 0 )
  begin dup scalar? 0= while
    dup >r hd of-that-kind? if 2drop r> hd exit then  r> tl
  repeat drop 2drop 0 ;
: levels-asked ( name -- level true | false )
  descr-value ?dup 0= if false exit then
  dup >r notation-levels r> dec ;
\ One that binds a variable has a word made of its signs (binding.fs), so those that begin
\ as the word does are looked at.
: bound-part ( name -- c-addr u true | false )   \ of a kind like term⨆_,_
  dup ends-in-text? if name-last string-text else drop s" " then
  s" term" behind 0= if false exit then
  2dup s" ,_" search nip nip if true else 2drop false then ;
: begins-as? ( c-addr u name -- flag )   \ with the first character of c-addr u
  {: a u name :}  name bound-part if a a u lean-char nip string-prefix? else false then ;
: says-word? ( c-addr u name -- flag )
  levels-none levels-asked dup if nip binds? and then
  if binding-word compare 0= else 2drop false then ;
: binding-of ( c-addr u name -- c-addr u name | c-addr u 0 )
  {: a u name :}  a u  a u name begins-as? 
  if a u name says-word? name counts? and name and else 0 then ;
: kind-asked ( c-addr u kinds -- name | 0 )
  {: a u kinds :}  a u kinds kind-found ?dup if exit then
  a u kinds ['] binding-of list-first nip nip ;
: levels-in ( c-addr u kinds -- level true true | false true | c-addr u false )
  >r 2dup r> kind-asked dup if nip nip levels-none levels-asked true then ;
:noname ( c-addr u -- level true | false )
  ['] levels-in open-first 0= if 2drop levels-none false then ; is levels-of

\ (Lean forgets the tokens of a local notation where its section ends, not its kind.)
:noname ( c-addr u -- flag )
  ak ak-context @ 0= if 2drop true exit then
  msg-new asked-env counted token-table {: s trie :}
  trie s token-found  dup scalar? 0= swap dec  trie dec s dec ; is token-now?

lf-text set-current
: asking ( i*x pmctx xt -- j*x )
  swap ak ak-context cell-with ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
