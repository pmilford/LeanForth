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
require ../lib/bits.fs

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
import: expr-mk-lit      Lean.Expr.lit._override       ( l -- e )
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

import: expr-mk-fvar     Lean.Expr.fvar._override      ( n -- e )
import: level-mk-param   Lean.Level.param._override    ( n -- l )
\ (old and new are borrowed.)
import: name-replace     Lean.Name.replacePrefix       ( n old new -- n' )

lf-bridge set-current
\ A borrowed object as one more reference to it.
: counted ( x -- x ) dup inc ;
\ The name with one more part, a Lean String (taken) or a text: T and s" rec" give T.rec.
: name-child ( name s -- name' ) swap counted swap name-mk-str ;
: name-dot ( name c-addr u -- name' ) mk-string name-child ;
\ The type Prop, a new object.
: prop-type ( -- e ) 0 box expr-mk-sort ;
\ ---- kinds
0 constant k-bvar   1 constant k-fvar   2 constant k-mvar   3 constant k-sort
4 constant k-const  5 constant k-app    6 constant k-lam    7 constant k-pi
8 constant k-let    9 constant k-lit    10 constant k-mdata 11 constant k-proj
macro: expr-kind ( e -- k ) ptr-tag ;macro
macro: level-kind ( l -- k ) obj-tag ;macro   \ zero is box 0

\ ---- fields (borrowed); a scalar field past n object fields and the data
: past-data ( nobjs -- off ) cells 8 + ;
macro: app-fn ( e -- f ) 0 ctor-get ;macro
macro: app-arg ( e -- a ) 1 ctor-get ;macro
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
\ Seen through mdata: a node, and the head of e with its number of arguments.
lf-bridge-private set-current
: marked? ( e -- flag ) expr-kind k-mdata = ;
: peeled ( e -- e' ) begin dup marked? while mdata-expr repeat ;
: peeled-spine ( e -- head n )
  0 swap begin peeled dup app? while app-fn swap 1+ swap repeat swap ;
\ xt ( i*x forall -- j*x ) on each forall that e begins with, as written: no definition is
\ unfolded; mdata is passed over.
: foralls-each ( i*x e xt -- j*x )
  {: e xt :}  begin e peeled to e  e expr-kind k-pi = while
    e xt execute  e binding-body to e repeat ;
\ How many xt ( n on? forall -- n' on?' ) counts, from 0 true on.
: foralls-counted ( e xt -- n ) {: e xt :}  0 true e xt foralls-each drop ;
lf-bridge set-current

\ ---- the cached data (rt's expr-data: the scalar past the objects, a level's too)
macro: expr-hash ( e -- u ) expr-data u32-mask and ;macro
macro: loose-bvar-range ( e -- n ) expr-data 44 rshift ;macro
: has-loose-bvars? ( e -- flag ) loose-bvar-range 0<> ;
lf-bridge-private set-current
: data-bit? ( o n -- flag ) swap expr-data swap mask-bit? ;
lf-bridge set-current
: has-fvar? ( e -- flag ) 40 data-bit? ;
: has-expr-mvar? ( e -- flag ) 41 data-bit? ;
: has-level-mvar? ( e -- flag ) 42 data-bit? ;
: has-level-param? ( e -- flag ) 43 data-bit? ;
: has-mvar? ( e -- flag ) expr-data 3 41 lshift and 0<> ;
\ zero's data is Lean's mkData 2221.
macro: level-data ( l -- u ) dup scalar? if drop 2221 else expr-data then ;macro
: level-hash ( l -- u ) level-data u32-mask and ;
: level-depth ( l -- n ) level-data 40 rshift u32-mask and ;
: level-has-mvar? ( l -- flag ) level-data 32 mask-bit? ;
: level-has-param? ( l -- flag ) level-data 33 mask-bit? ;
: level-arg ( l -- l' ) 0 ctor-get ;          : level-rhs ( l -- l' ) 1 ctor-get ;
\ Level kinds (level-kind); zero is box 0.
0 constant l-zero   1 constant l-succ   2 constant l-max    3 constant l-imax
4 constant l-param  5 constant l-mvar
\ Names: anonymous (box 0), Name.str 1 (prefix, String), Name.num 2 (prefix, Nat).
: name-str? ( n -- flag ) obj-tag 1 = ;
macro: name-pre ( n -- n' ) 0 ctor-get ;macro
macro: name-last ( n -- x ) 1 ctor-get ;macro
\ Lists and pairs (List's cons and Prod's mk): head or first, tail or second.
macro: hd ( list -- x ) 0 ctor-get ;macro
: tl ( list -- list' ) 1 ctor-get ;
: pair-parts ( x -- first second ) dup hd swap tl ;
: both-cons? ( l1 l2 -- l1 l2 flag ) over scalar? over scalar? or 0= ;
\ Two Lists of one length whose elements are pairwise equal as xt ( x1 x2 -- flag ) says:
\ Lean's List BEq (both borrowed).
: lists= ( l1 l2 xt -- flag ) {: xt :}
  begin both-cons? while
    2dup ['] hd 2each xt execute 0= if 2drop false exit then ['] tl 2each
  repeat scalar? swap scalar? and ;

\ ---- shapes: an object of a module file may be any object, so a reader of objects it did
\ not make asks for a node's shape before its field words read it (bridge/export.fs).
\ x is a constructor of tag t with n object fields and room for u scalar bytes.
: shaped? ( x t n u -- flag ) {: x t n u :}
  x scalar? if false exit then
  x ptr-tag t = x ctor-num-objs n = and x object-byte-size n cells /ctor + u + < 0= and ;
\ An Int (a scalar or a big number), a Nat (the same, a big number above 0: a module file
\ can hold another, damaged), a String, an object at all (no scalar).
: int-shaped? ( x -- flag ) dup scalar? if drop true else ptr-tag tag-mpz = then ;
: nat-shaped? ( x -- flag )
  dup int-shaped? 0= if drop false exit then
  dup scalar? if drop true else mpz-sign @ 0> then ;
macro: string-shaped? ( x -- flag )
  dup scalar? if drop false else ptr-tag tag-string = then ;macro
macro: object? ( x -- flag ) scalar? 0= ;macro
\ The name of n's first part, borrowed; anonymous has none (Lean's Name.getRoot).
: name-root ( n -- n' )
  begin dup scalar? if exit then dup name-pre object? while name-pre repeat ;
\ n's own link of a Name: str (tag 1) of a prefix and a String, or num (tag 2) of a
\ prefix and a Nat, with its hash; the prefix is not looked at.
: name-link? ( n -- flag )
  dup obj-tag dup 1 3 within 0= if 2drop false exit then
  {: n t :} n t 2 8 shaped? 0= if false exit then
  n name-last t 1 = if string-shaped? else nat-shaped? then ;
\ n is a Name: links down to anonymous (box 0).
: name-shaped? ( n -- flag )
  begin dup object? while dup name-link? 0= if drop false exit then name-pre repeat
  0 box = ;
\ l's own node of a Level: zero (box 0), or succ, max, imax, param or mvar with its data
\ (its children are not looked at).
create level-objs 0 , 1 , 2 , 2 , 1 , 1 ,
: level-shaped? ( l -- flag )
  dup scalar? if 0 box = exit then dup obj-tag dup 1 6 within 0= if 2drop false exit then
  dup cells level-objs + @ 8 shaped? ;
\ l is a List: cons cells (tag 1, two fields) ending in nil (box 0); the elements are
\ checked where they are read.
: list-shaped? ( l -- flag )
  begin dup object? while dup 1 2 0 shaped? 0= if drop false exit then tl repeat 0 box = ;
\ A List whose every element x passes xt ( x -- flag ): list-of? ( l xt -- flag ).
: list-of? ( l xt -- flag )
  over list-shaped? 0= if 2drop false exit then
  swap [: ( xt x -- xt flag ) over execute 0= ;] list-first nip 0= ;
: array-shaped? ( a -- flag ) dup object? if ptr-tag tag-array = else drop false then ;
\ A Literal: natVal (tag 0) of a Nat or strVal (tag 1) of a String.
: lit-shaped? ( lit -- flag )
  dup object? 0= if drop false exit then
  dup obj-tag dup 2 u< 0= if 2drop false exit then
  {: l t :} l t 1 0 shaped? 0= if false exit then
  l 0 ctor-get t if string-shaped? else nat-shaped? then ;
lf-bridge-private set-current
\ Each Expr kind's object fields; lam, forallE and letE end in a byte after the data.
create expr-objs 1 , 1 , 1 , 1 , 2 , 2 , 3 , 3 , 4 , 1 , 2 , 3 ,
: expr-objs@ ( k -- n ) cells expr-objs + @ ;
: expr-bytes ( k -- u ) k-lam k-let 1+ within 1 and 8 + ;
\ The fields an Expr walk descends into (replace.fs) are objects: so it may read their
\ kinds.
: child? ( e i -- flag ) ctor-get object? ;
\ Fields i and i+1 of e are objects.
: two? ( e i -- flag ) {: e i :} e i child? e i 1+ child? and ;
: children? ( e k -- flag ) case
    k-app of 0 two? endof  k-lam of 1 two? endof  k-pi of 1 two? endof
    k-let of dup 1 two? swap 3 child? and endof
    k-mdata of 1 child? endof  k-proj of 2 child? endof  nip true swap endcase ;
: info-ok? ( e k -- flag )
  dup k-lam = swap k-pi = or if binding-info 4 u< else drop true then ;
: level-field? ( l -- flag ) dup scalar? if 0 box = else drop true then ;
\ The fields a reader of e itself reads: a const's name and levels, a sort's level, a
\ bvar's index, a lit's value, a proj's structure name and index.
\ e's name field (read by xt-name) a Name, and xt-rest true of e.
: named-and? ( e xt-name xt-rest -- flag ) {: xn xr :}
  dup xn execute name-shaped? swap xr execute and ;
: levels-ok? ( e -- flag ) const-levels list-shaped? ;
: idx-ok? ( e -- flag ) proj-idx nat-shaped? ;
: const-ok? ( e -- flag ) ['] const-name ['] levels-ok? named-and? ;
: proj-ok? ( e -- flag ) ['] proj-sname ['] idx-ok? named-and? ;
: leaf-ok? ( e k -- flag ) case
    k-const of const-ok? endof  k-sort of sort-level level-field? endof
    k-bvar of bvar-idx nat-shaped? endof  k-lit of lit-value lit-shaped? endof
    k-proj of proj-ok? endof  nip true swap endcase ;
lf-bridge set-current
\ e is an Expr node: a kind's constructor, its Expr children objects, a binder's info a
\ BinderInfo (below 4), and the fields leaf-ok? names well formed. A binder's or let's
\ name, a level's own nodes and each list element are checked where they are read.
: expr-shaped? ( e -- flag )
  dup object? 0= if drop false exit then dup ptr-tag dup 12 u< 0= if 2drop false exit then
  {: e k :} e k k expr-objs@ k expr-bytes shaped? 0= if false exit then
  e k children? e k info-ok? and e k leaf-ok? and ;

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
