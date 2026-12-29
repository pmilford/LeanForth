\ The machine code of the values that a function's variables get: one word for each kind of
\ expression (il.fs), as emit.fs has one for each, which is the reference for what they do.
\ Untrusted; loaded where native-host? is true.
\
\ value, ( e ty x -- )  makes the code of expression e, of type ty, for variable x. Each
\ word here reads its variables with use, takes a register for the result and says so with
\ now-in; or it calls a word of the runtime. in-place ( xt -- xt' | 0 ) is asked first for
\ a runtime word: words.fs has the code of some, xt' ( x -- ), arguments gathered.
\ What emit.fs refuses is refused here, by the same THROW; a constructor above 4,096 bytes
\ and an application to more than 16 arguments are refused too and stay with emit.fs.
\
\ State: none of its own.

base @ decimal
require ../../rt/ctor.fs
require ../../rt/closure.fs
require ../../rt/string.fs
require ./calls.fs

lf-il order+  lf-il-private order+  lf-native order+  lf-il-native module-open
rt-needs known-ctor? known-ctor alloc-closure cstr-to-nat mk-string-unchecked

\ ---- Fields of objects, by type.
: no-type ( .. -- ) why-type emit-fail ;
14 ' no-type xt-table: loads    14 ' no-type xt-table: stores
' ld8, ty-u8 loads xt-table!    ' ld16, ty-u16 loads xt-table!   ' ld32, ty-u32 loads xt-table!
' ld32, ty-float32 loads xt-table!   ' ld, ty-u64 loads xt-table!
' ld, ty-usize loads xt-table!  ' ld, ty-float loads xt-table!
' st8, ty-u8 stores xt-table!   ' st16, ty-u16 stores xt-table!  ' st32, ty-u32 stores xt-table!
' st32, ty-float32 stores xt-table!  ' st, ty-u64 stores xt-table!
' st, ty-usize stores xt-table! ' st, ty-float stores xt-table!
: field-at ( i -- disp ) 1+ cells ;
7 constant tag-at   \ the header's last byte
: read, ( x disp base ty -- )   \ base's register is pinned
  >r fresh-reg {: x disp base reg :}
  disp base reg r> loads xt-table@ execute  x reg now-in ;
: proj-value, ( e ty x -- )
  nip swap dup expr-i @ field-at swap expr-x @ use ty-u64 read, ;
: scalar-value, ( e ty x -- )
  {: e ty x :}  x  e expr-i @ field-at e expr-offset @ +  e expr-x @ use  ty read, ;

\ ---- Objects made. (The bytes after the last scalar field are 0, as alloc-ctor's.)
: tail-cleared, ( n u -- ) swap cells + >r 0 r> rax st#, ;
: object-new, ( info -- )   \ in rax
  ci-shape dup aligned {: tag n u room :}
  n room [rt] known-ctor? 0= if why-other emit-fail then
  tag n room [rt] known-ctor rcx lit, small-new call,  rcx lit, rcx 0 rax st,
  room u <> if n room tail-cleared, then ;
: fields-stored ( ys reg -- )
  {: ys reg :}  ys items 0 ?do ys i item @ i field-at reg arg-stored loop ;
: ctor-value, ( e ty x -- )
  nip {: e x :}  e expr-info @ object-new,  fresh-reg {: reg :}
  rax reg mov,  e expr-ys @ reg fields-stored  x reg now-in ;
: field-released, ( reg i -- )   \ and box 0 in its place, as ctor-release
  field-at swap 2dup rcx ld,  rcx true down,  1 -rot st#, ;
: exclusive-tested, ( reg -- ) 1 0 rot cmp#-with32, ;
: reset-value, ( e ty x -- )
  nip fresh-reg {: e x reg :}  e expr-x @ use reg mov,
  reg exclusive-tested,  cc-<> jump-if-later,
  e expr-i @ 0 ?do reg i field-released, loop  jump-later,
  swap lands  reg false down,  1 reg lit,  lands  x reg now-in ;
: retagged, ( e reg -- )
  over expr-updt @ if swap expr-info @ ci-cidx @ rax lit, rax tag-at rot st8, else 2drop then ;
: reuse-value, ( e ty x -- )
  nip fresh-reg {: e x reg :}  e expr-x @ use reg mov,
  reg bit0-tested,  cc-= jump-if-later,
  e expr-info @ object-new,  rax reg mov,  jump-later,
  swap lands  e reg retagged,  lands  e expr-ys @ reg fields-stored  x reg now-in ;
: shared-value, ( e ty x -- )
  nip fresh-reg {: e x reg :}
  e expr-x @ use exclusive-tested,  cc-<> reg bool,  x reg now-in ;

\ ---- Constants: the cell is read when it holds the value already, or is not 0 when the
\ code runs; else constant-value is asked, as for one not made yet.
: made? ( info -- flag )
  dup info-lazy @ if info-lazy @ lazy-read = else info-maker @ 0= then ;
: its-cell ( info -- a-addr | 0 ) dup info-lazy @ if dup cell-ready then info-cell @ ;
: cell-read, ( x a-addr -- ) fresh-reg tuck ld-abs, now-in ;
: cell-or-asked, ( x info a-addr -- )
  fresh-reg {: x info cell reg :}
  cell reg ld-abs,  reg tested  cc-<> jump-if-soon,
  info rax lit,  constant-code call,  rax reg mov,  lands-soon  x reg now-in ;
: constant-value, ( x info -- )
  dup its-cell {: x info cell :}
  cell 0= if x info constant-code asked, exit then
  info made? if x cell cell-read, else x info cell cell-or-asked, then ;

\ ---- Calls.
defer in-place ( xt -- xt' | 0 )
: failed-call, ( x info -- ) number+ ['] failed-call called, ;
: args-kept ( ys skip -- )   \ but those that the callee does not take, a bit for each
  swap item-bounds ?do
    i @ over 1 and if dup 0< if drop else used then else arg+ then  1 rshift
  cell +loop drop ;
: word-called, ( x info -- )
  dup info-xt @ in-place ?dup if nip execute exit then
  dup info-imm @ if why-type emit-fail then  info-xt @ called, ;
: call-value, ( e ty x -- )
  nip swap dup callee {: x e info :}
  info unusable? if x info failed-call, exit then
  e info ys-fit 2drop
  info info-kind @ info-constant = if x info constant-value, exit then
  e expr-ys @ info info-skip @ args-kept  x info word-called, ;
: closure-new, ( info n -- )   \ in r8
  over info-xt @ number+  swap info-arity @ number+  number+
  s" alloc-closure" runtime called-with, ;
: closure-field ( i -- disp ) 3 + cells ;
: closure-filled ( ys -- )   \ every variable is at home
  dup items 0 ?do dup i item @ i closure-field r8 arg-stored loop drop ;
: closure-value, ( e ty x -- )
  nip swap dup callee {: x e info :}
  info unusable? if x info failed-call, exit then
  info info-kind @ info-function <> if why-callee emit-fail then
  e info ys-fewer 2drop
  info e expr-ys @ items closure-new,  e expr-ys @ closure-filled  x result-in ;
: apply-value, ( e ty x -- )
  nip swap dup expr-ys @ dup items max-apply > if why-other emit-fail then
  0 args-kept  dup expr-x @ arg+
  lw lw-em @ swap expr-ys @ items apply-word runtime called, ;

\ ---- Boxes: of 64 bits and of a Float32 an object, else the number shifted.
: own-box? ( ty -- flag ) dup boxed-own? swap ty-u32 <> and ;
: boxed, ( from to -- ) >r dup r@ lea+, 1 r> or#, ;
: box-value, ( e ty x -- )
  nip swap dup expr-ty @ boxable {: x e ty :}
  ty own-box? if e expr-x @ arg+
    x lw lw-em @ s" box-" ty ty-word runtime called, exit then
  e expr-x @ use fresh-reg tuck boxed,  x swap now-in ;
: unbox-value, ( e ty x -- )
  swap boxable {: e x ty :}  e expr-x @ use
  ty own-box? if x cell rot ty read, exit then
  fresh-reg tuck mov,  1 over shr#,  x swap now-in ;

\ ---- Literals that are made when the code runs: their text stays in the dictionary.
: text+ ( c-addr u -- ) here over 2>r  mem, align  2r> swap number+ number+ ;
: number-value, ( e ty x -- )
  nip swap expr-lit @ cell-count text+  s" cstr-to-nat" runtime called, ;
: string-value, ( e ty x -- )
  nip swap expr-lit @ cell-count  2dup utf8-count >r text+ r> number+
  s" mk-string-unchecked" runtime called, ;

: bad-value ( e ty x -- ) why-other emit-fail ;
14 ' bad-value xt-table: values
' ctor-value, il-ctor values xt-table!     ' reset-value, il-reset values xt-table!
' reuse-value, il-reuse values xt-table!   ' proj-value, il-proj values xt-table!
' proj-value, il-uproj values xt-table!    ' scalar-value, il-sproj values xt-table!
' call-value, il-fap values xt-table!      ' closure-value, il-pap values xt-table!
' apply-value, il-ap values xt-table!      ' box-value, il-box values xt-table!
' unbox-value, il-unbox values xt-table!   ' number-value, il-num values xt-table!
' string-value, il-str values xt-table!    ' shared-value, il-isshared values xt-table!
: value, ( e ty x -- ) 2 pick expr-kind @ values xt-table@ execute ;
module-close order- order- order-
base !
