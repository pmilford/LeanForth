\ Lean 4.35.0's Expr, Level and Name objects as kernel/expr.h, level.h and
\ util/name.h read them: kinds, fields, the cached data's parts, the Lean
\ constructors C++ calls (imports, words.fs) and the update words that give
\ back the node itself when no child changed (expr.cpp 307-361, level.cpp
\ 301-316). Untrusted.
\
\ Layout (the runtime's, Lean's own): an Expr is a constructor whose tag is
\ its kind, 0 bvar 1 fvar 2 mvar 3 sort 4 const 5 app 6 lam 7 forallE 8 letE
\ 9 lit 10 mdata 11 proj (expr_kind), its object fields in Lean's order, then
\ its data (a UInt64), then lam's and forallE's binder info or letE's nondep
\ (a byte). A Level: tag 0 zero 1 succ 2 max 3 imax 4 param 5 mvar, objects,
\ data; zero is box 0, its data Lean's constant mkData 2221 (Level.data). A
\ Name: box 0 (anonymous), or tag 1 str and 2 num of a prefix and a part,
\ with its hash. FVarId, MVarId and LMVarId are their Name; MData is
\ its list of pairs; a Literal is tag 0 natVal or 1 strVal of one field.
\
\ Counts, as C++'s expr values hold them: a field read (app-fn ...) borrows;
\ an update word ( e x'... -- r ) consumes the new children and gives a
\ counted result: e itself (counted once more, the children let go) when
\ every new child is the old one, else a new node by Lean's constructor.
\
\ Public (lf-bridge): the kinds k-bvar .. k-proj, expr-kind, the field words
\ (app-fn app-arg binding-name binding-domain binding-body binding-info
\ let-name let-type let-value let-body let-nondep mdata-data mdata-expr
\ proj-sname proj-idx proj-expr bvar-idx fvar-name mvar-name sort-level
\ const-name const-levels lit-value level-arg level-rhs), app? get-app-fn
\ app-args#, the data words (expr-hash loose-bvar-range
\ has-loose-bvars? has-fvar? has-expr-mvar? has-level-mvar? has-level-param?
\ has-mvar?), level-kind level-data level-hash level-depth level-has-mvar?
\ level-has-param?, the List and Prod fields hd tl and both-cons?, the update
\ words update-app update-binding update-let update-mdata update-proj
\ update-sort update-const update-succ, update-binding-info, and field+; the
\ imports of Lean's constructors and of the metavariable context.
\
\ Example (with a seed's Lean loaded and bound, as tests/bridge do):
\   0 box expr-mk-bvar dup loose-bvar-range .  dec   \ prints 1
\
\ State: none. Requires words.fs, data.fs and src/rt.

base @ decimal
require ./words.fs
require ./data.fs
require ../rt/ctor.fs
require ../lib/u32.fs

bridge-open
\ ---- Lean functions C++ calls (each consumes its arguments, as C's obj_arg)
import: expr-mk-bvar     Lean.Expr.bvar._override      ( n -- e )
import: expr-mk-sort     Lean.Expr.sort._override      ( l -- e )
import: expr-mk-const    Lean.Expr.const._override     ( n ls -- e )
import: expr-mk-app      Lean.Expr.app._override       ( f a -- e )
import: expr-mk-lambda   Lean.Expr.lam._override       ( n t b bi -- e )
import: expr-mk-forall   Lean.Expr.forallE._override   ( n t b bi -- e )
import: expr-mk-let      Lean.Expr.letE._override      ( n t v b nondep -- e )
import: expr-mk-mdata    Lean.Expr.mdata._override     ( m e -- e )
import: expr-mk-proj     Lean.Expr.proj._override      ( s i e -- e )
import: level-mk-succ    Lean.Level.succ._override     ( l -- l' )
import: level-mk-max     Lean.Level.max._override      ( l1 l2 -- l )
import: level-mk-imax    Lean.Level.imax._override     ( l1 l2 -- l )
import-boxed: data-value-beq Lean.instBEqDataValue.beq._boxed ( v1 v2 -- u8 )
import: get-lmvar-assignment - ( mctx mid -- option )
import: assign-lmvar     -                             ( mctx mid l -- mctx' )
import: get-mvar-assignment -                          ( mctx mid -- option )
import: get-delayed-mvar-assignment -                  ( mctx mid -- option )
import: assign-mvar      -                             ( mctx mid e -- mctx' )

lf-bridge set-current
\ ---- kinds
0 constant k-bvar   1 constant k-fvar   2 constant k-mvar   3 constant k-sort
4 constant k-const  5 constant k-app    6 constant k-lam    7 constant k-pi
8 constant k-let    9 constant k-lit    10 constant k-mdata 11 constant k-proj
: expr-kind ( e -- k ) ptr-tag ;
: level-kind ( l -- k ) obj-tag ;   \ zero is box 0

\ ---- fields (borrowed); a scalar field past n object fields and the data
: past-data ( nobjs -- off ) cells 8 + ;
: app-fn ( e -- f ) 0 ctor-get ;              : app-arg ( e -- a ) 1 ctor-get ;
: binding-name ( e -- n ) 0 ctor-get ;        : binding-domain ( e -- d ) 1 ctor-get ;
: binding-body ( e -- b ) 2 ctor-get ;
: binding-info ( e -- u8 ) 3 past-data ctor-get-uint8 ;
: let-name ( e -- n ) 0 ctor-get ;            : let-type ( e -- t ) 1 ctor-get ;
: let-value ( e -- v ) 2 ctor-get ;           : let-body ( e -- b ) 3 ctor-get ;
: let-nondep ( e -- u8 ) 4 past-data ctor-get-uint8 ;
: mdata-data ( e -- m ) 0 ctor-get ;          : mdata-expr ( e -- x ) 1 ctor-get ;
: proj-sname ( e -- n ) 0 ctor-get ;          : proj-idx ( e -- i ) 1 ctor-get ;
: proj-expr ( e -- x ) 2 ctor-get ;
: bvar-idx ( e -- i ) 0 ctor-get ;            : fvar-name ( e -- n ) 0 ctor-get ;
: mvar-name ( e -- n ) 0 ctor-get ;           : sort-level ( e -- l ) 0 ctor-get ;
: const-name ( e -- n ) 0 ctor-get ;          : const-levels ( e -- ls ) 1 ctor-get ;
: lit-value ( e -- l ) 0 ctor-get ;
: app? ( e -- flag ) expr-kind k-app = ;
\ An fvar or an mvar (a local or a metavariable): Lean's kinds 1 and 2.
: local-var? ( e -- flag ) expr-kind k-fvar k-mvar 1+ within ;
\ An application's head, and its number of arguments.
: get-app-fn ( e -- f ) begin dup app? while app-fn repeat ;
: app-args# ( e -- n ) 0 swap begin dup app? while app-fn swap 1+ swap repeat drop ;

\ ---- the cached data (rt's expr-data: the scalar past the objects, a level's too)
: expr-hash ( e -- u ) expr-data u32-mask and ;
: loose-bvar-range ( e -- n ) expr-data 44 rshift ;
: has-loose-bvars? ( e -- flag ) loose-bvar-range 0<> ;
lf-bridge-private set-current
: data-bit? ( o n -- flag ) swap expr-data swap rshift 1 and 0<> ;
lf-bridge set-current
: has-fvar? ( e -- flag ) 40 data-bit? ;
: has-expr-mvar? ( e -- flag ) 41 data-bit? ;
: has-level-mvar? ( e -- flag ) 42 data-bit? ;
: has-level-param? ( e -- flag ) 43 data-bit? ;
: has-mvar? ( e -- flag ) expr-data 3 41 lshift and 0<> ;
\ zero's data is Lean's mkData 2221.
: level-data ( l -- u ) dup scalar? if drop 2221 else expr-data then ;
: level-hash ( l -- u ) level-data u32-mask and ;
: level-depth ( l -- n ) level-data 40 rshift u32-mask and ;
: level-has-mvar? ( l -- flag ) level-data 32 rshift 1 and 0<> ;
: level-has-param? ( l -- flag ) level-data 33 rshift 1 and 0<> ;
: level-arg ( l -- l' ) 0 ctor-get ;          : level-rhs ( l -- l' ) 1 ctor-get ;
\ Level kinds (level-kind); zero is box 0.
0 constant l-zero   1 constant l-succ   2 constant l-max    3 constant l-imax
4 constant l-param  5 constant l-mvar
\ Names: anonymous (box 0), Name.str 1 (prefix, String), Name.num 2 (prefix, Nat).
: name-str? ( n -- flag ) obj-tag 1 = ;
: name-pre ( n -- n' ) 0 ctor-get ;           : name-last ( n -- x ) 1 ctor-get ;
\ Lists and pairs (List's cons and Prod's mk): head or first, tail or second.
: hd ( list -- x ) 0 ctor-get ;               : tl ( list -- list' ) 1 ctor-get ;
: both-cons? ( l1 l2 -- l1 l2 flag ) over scalar? over scalar? or 0= ;

\ ---- updates: e itself (counted once more, the new children let go) when every new
\ child is e's own, else a new node
lf-bridge set-current
: field+ ( e i -- x ) ctor-get dup inc ;
: update-app ( e f' a' -- r ) {: e f a :}
  f e app-fn = a e app-arg = and if f dec a dec e dup inc exit then  f a expr-mk-app ;
\ update_binding with e's own binder info, and with bi given (expr.cpp 328-340).
: update-binding-info ( e d' b' bi -- r ) {: e d b bi :}
  d e binding-domain = b e binding-body = and bi e binding-info = and
  if d dec b dec e dup inc exit then
  e 0 field+ d b bi  e expr-kind k-pi = if expr-mk-forall else expr-mk-lambda then ;
: update-binding ( e d' b' -- r ) 2 pick binding-info update-binding-info ;
: update-let ( e t' v' b' -- r ) {: e t v b :}
  t e let-type = v e let-value = and b e let-body = and
  if t dec v dec b dec e dup inc exit then  e 0 field+ t v b e let-nondep expr-mk-let ;
lf-bridge-private set-current
\ e when its one field i is x' (x' let go), else made by xt ( e x' -- r ).
: update1 ( e x' i xt -- r ) {: e x i xt :}
  e i ctor-get x = if x dec e dup inc exit then  e x xt execute ;
: new-mdata ( e x' -- r ) swap 0 field+ swap expr-mk-mdata ;
: new-proj ( e x' -- r ) >r dup 0 field+ swap 1 field+ r> expr-mk-proj ;
: new-sort ( e l' -- r ) nip expr-mk-sort ;
: new-const ( e ls' -- r ) swap 0 field+ swap expr-mk-const ;
: new-succ ( l l' -- r ) nip level-mk-succ ;
lf-bridge set-current
: update-mdata ( e x' -- r ) 1 ['] new-mdata update1 ;
: update-proj ( e x' -- r ) 2 ['] new-proj update1 ;
: update-sort ( e l' -- r ) 0 ['] new-sort update1 ;
: update-const ( e ls' -- r ) 1 ['] new-const update1 ;
: update-succ ( l l' -- r ) 0 ['] new-succ update1 ;
bridge-close
base !
