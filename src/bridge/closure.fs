\ The closure writer of the kernel bridge: a constant of Lean 4.35.0 after
\ every constant it depends on, each given once, as lean4export's
\ dumpConstant orders them (LeanExport/Basic.lean 252-424): the constants of
\ its type and value first (getUsedConstants: a node's children in the order
\ domain, body, function, argument), Nat before a number literal and
\ Char.ofNat and String.ofList before a string literal; Eq before the
\ quotient's four constants, written in the order Quot, Quot.mk, Quot.lift,
\ Quot.ind; an inductive type's whole block as one unit (each type of its
\ "all" list with its constructors, then the block's recursors in Lean's
\ NameSet order, by the name's hash; the constants of each type, constructor
\ and recursor, then those of the recursors' rules, before it); a constructor
\ or a recursor by its block. Values are always followed. Untrusted: it
\ decides what is written and in which order, never a verdict. Its two callers
\ are the module files' writer (bridge/module-export.fs, slice 6d: one export of a
\ whole library) and elab's session (bridge/session.fs, slice 6a2: one step of the
\ kernel's session for each unit).
\
\ The caller gives three hooks, cl-start ( find recs emit -- ), which starts a
\ closure with nothing written:
\   find ( name -- cinfo true | false )  the constant of a name, borrowed; the
\       object must live as long as the closure (it is known by its address);
\   recs ( name -- list | 0 )            the names of the recursors of the
\       inductive type name's block, a Lean List (the closure lets it go), or 0;
\   emit ( i*x n xt -- outcome )         one unit: xt ( i*x -- ) writes it with
\       bridge/export.fs's words (bx-cinfo, bx-quot, bx-block or bx-group) from its n
\       arguments (objects, borrowed), at most cl-args-most.
\ Words (lf-bridge):
\   cl-dump ( name -- )   the constant and what it needs, whatever is not
\                         written yet; nothing once the closure is refused
\   cl-deps ( e -- )      the same for each constant the expression e uses
\   cl-names ( names -- ) the same for a Lean Array of constants' names (borrowed), when
\                         the caller has no expression that uses them
\   cl-known? ( cinfo -- flag )  this object was met before; cl-written? ( cinfo -- flag )
\                         it was written
\   cl-ok? ( -- flag )  cl-outcome ( -- outcome )  the first refusal stays;
\       cl-quietly ( i*x xt -- j*x )  xt run; whatever it refuses is let go, and what was
\       refused before stays (xt dumps nothing);
\       cl-refuse ( s outcome -- ) refuses (s consumed), cl-reason ( -- s | 0 )
\       is the first refusal's reason (0 when emit refused), cl-culprit
\       ( -- name | 0 ) the constant it is about, both borrowed; cl-withheld? ( -- flag )
\       that one is unsafe or partial and refused as invalid, with a reason: a safe
\       constant uses it, or its own record is malformed. It asks the find hook, which can
\       hold a constant or read a module
\   cl-asking! ( flag -- )  true: what cl-deps and cl-names are called for next is itself
\       unsafe or partial, so it may use such constants (ADR 0027 U1); cl-start: false. It
\       stays until it is said again: each entry of session.fs says it first
\   cl-hold ( cinfo -- )  this object counts as written: the caller has it already
\   cl-had! ( xt -- )     xt ( cinfo -- flag ) asked of each constant met first,
\       before what it uses: true, the caller has it and all it uses (cl-start: none)
\   cl-own-names! ( names -- )  the names of a block being added, a List (borrowed
\       until the next call; none is box 0): cl-deps passes them by in e itself, though
\       find does not know them; a constant that e needs may not use them
\   cl-mine! ( xt -- )   another test of the names to pass by, xt ( name -- flag ), which
\       may refuse (cl-refuse); cl-start gives the test of cl-own-names!'s List back
\   cl-bare! ( xt -- )    xt ( name -- flag ) asked of a name that find does not know:
\       true, what uses it is written with the name alone, which the kernel then does not
\       know either; false, the closure is refused (cl-start: false for each)
\   cl-stated! ( xt -- )  xt ( cinfo -- flag ) asked of each constant of a simple kind:
\       true, a theorem whose proof is not asked for, nor what only that uses (the emit
\       hook writes it without; cl-start: none). cl-stated? ( cinfo -- flag ) asks it
\   as-axiom ( cinfo -- cinfo' )  a new axiom of that constant's name and type
\   cl-again ( -- )       after a refusal, the closure is ok again: the constants met and
\       not written have failed, and a cl-dump that reaches one of them refuses with the
\       same outcome, reason and culprit, writing nothing (a caller that goes on)
\   cl-forget ( -- )      instead of cl-again, when what was asked for may leave no trace:
\       a refusal of the emit hook is kept as cl-again keeps it (the constant itself is at
\       fault), after any other the constants met and not written are met no more
\   cl-new? ( cinfo -- flag )  true once for each object: the caller, who keeps what it
\       gives to the closure alive, has it from now on
\   cl-at-once ( i*x n xt -- outcome )  the emit hook of one export: a unit written at
\   once cl-emit! ( emit -- )  another emit hook from now on; cl-done ( -- n ) the
\   constants
\       written; cl-free ( -- ) every name and mark let go.
\ Refused as invalid: a name find does not know (but for cl-bare!); a constant that is
\ unsafe or partial under a safe one, met before or not (Lean's kernel refuses that; under
\ one that is so itself it is dumped as any other); a block member of
\ another kind or unsafe; a type without recursors; a malformed list, rule or
\ expression; an unsafe or partial definition whose `all` list names others that are not
\ definitions of the same safety with the same list; a constant that its own dump did not
\ write (a constructor its type does not list, a recursor of no inductive type, a type
\ whose "all" list lacks it).
\ Unsupported: two recursors of a block with the same hash.
\
\ Example (bridge/module-export.fs, one export of every module):
\   ' const@ ' recs-of ' written cl-start   name cl-dump   cl-outcome
\
\ State: one context record, cl, so that each context writes its own closure; one at a
\ time in a context. Recursion: a constant's dump runs that of each constant it uses
\ before it is written, on the return stack, as lean4export recurses (the longest chain of
\ dependencies in all of Init is 134, in the closures measured of Mathlib 149); an
\ expression is walked by bridge/replace.fs's walk-each.

base @ decimal
require ../lib/sort.fs
require ../lib/bytes.fs
require ../lib/texts.fs
require ../lib/xt-table.fs
require ../lib/slab.fs
require ./names.fs
require ./level.fs   \ member?
require ./kexc.fs
require ./export.fs

bridge-open
lf-bridge set-current
3 constant cl-args-most
lf-bridge-private set-current
begin-structure /cl
  field: cl-find-xt  field: cl-recs-xt  field: cl-emit-xt     \ the caller's hooks
  field: cl-status          \ ok, or the first refusal
  field: cl-why             \ its reason, a Lean String, or 0
  field: cl-about           \ the constant it is about, a Name, or 0
  /memo +field cl-marks     \ a ConstantInfo's address -> met (1), written (2),
                            \ failed (3 and more: with failure mark - 3) or none (0)
  /slab +field cl-open      \ the constants met, but for the newest that are written
  /slab +field cl-failures  \ the refusals gone on after (cl-again): /failure each
  /sorter +field cl-sorter  \ a block's recursors, by their names' hashes
  field: cl-own             \ the names of the block being added, a List (borrowed)
  field: cl-mine-xt         \ the test of the names cl-deps passes by
  field: cl-pass-xt         \ the one in use: that, or none inside a constant
  field: cl-had-xt          \ whether the caller has a constant already
  field: cl-bare-xt         \ whether a name without a constant may stay one
  field: cl-stated-xt       \ whether a theorem goes out by its statement alone
  field: cl-asking          \ true: what uses the constants met is unsafe or partial
  field: cl-written         \ the constants written
  field: cl-unit-refused    \ true: the emit hook refused the last unit
  field: cl-nat  field: cl-char  field: cl-string  field: cl-eq
  4 cells +field cl-quots   \ Names made for the closure: eight cells, from cl-nat
end-structure
begin-structure /failure
  field: failure-status  field: failure-why  field: failure-about
end-structure
/cl context-record: cl

\ ---- Refusals: the first one's outcome, reason and constant are kept.
lf-bridge set-current
: cl-outcome ( -- outcome ) cl cl-status @ ;
: cl-ok? ( -- flag ) cl-outcome ok? ;
: cl-reason ( -- s | 0 ) cl cl-why @ ;
: cl-culprit ( -- name | 0 ) cl cl-about @ ;
: cl-refuse ( s outcome -- )
  cl-ok? if cl cl-status ! cl cl-why ! else drop dec then ;
lf-bridge-private set-current
: invalid ( s -- ) outcome-invalid cl-refuse ;
: bad-shape ( c-addr u -- ) 2>r s" malformed " msg-new 2r> msg+ invalid ;
: blame ( name -- ) cl-culprit if drop else counted cl cl-about ! then ;
: about ( name c-addr u -- s ) msg-new s" '" msg+ swap msg-name+ s" '" msg+ ;
: changed-text ( name -- s )
  s" it uses " about s" , which was another constant when it was elaborated" msg+ ;
: foreign-text ( name -- s )
  s" it uses " about s" , which is not what its module holds" msg+ ;
: dropped-text ( name -- s )
  s" it uses " about s" , which is not in the finished file" msg+ ;
: published-text ( name -- s )
  s" it uses " about s" , which the public part of its module gives as another constant"
  msg+ ;
: said ( name c-addr1 u1 c-addr2 u2 -- ) 2>r 2 pick blame about 2r> msg+ invalid ;
\ An outcome without a reason (the caller's emit): the constant is the reason.
: refused ( outcome -- ) cl cl-status outcome-first! ;
: no-refusal ( -- ) outcome-ok cl cl-status !  0 cl cl-why !  0 cl cl-about ! ;
lf-bridge set-current
: cl-quietly ( i*x xt -- j*x )
  cl cl-status @ cl cl-why @ cl cl-about @ {: xt st why about :}
  no-refusal xt execute  cl cl-why held-go  cl cl-about held-go
  st cl cl-status !  why cl cl-why !  about cl cl-about ! ;
lf-bridge-private set-current

\ ---- Names: from a dotted text, Lean's Name of its parts.
\ The name n with the first part of the text appended; the rest of the text.
: part+ ( n c-addr u -- n' c-addr' u' )
  2dup dotted-rest 2swap dotted-first mk-string >r rot r> name-mk-str -rot ;
: dotted ( c-addr u -- n ) 0 box -rot begin dup while part+ repeat 2drop ;
: name-is? ( name c-addr u -- flag )   \ the name of that dotted text
  dotted tuck name-eq 0<> swap dec ;
: last-part? ( name c-addr u -- flag )   \ the name's last part is that text
  {: name a u :}  name scalar? if false exit then
  name name-str? if name name-last string-text a u compare 0= else false then ;
\ Lean's own prefix of a private name: _private.MODULE.0.
: private? ( name -- flag ) name-root s" _private" last-part? ;
: made ( c-addr u a-addr -- ) >r dotted r> ! ;
texts-begin texts+ Quot Quot.mk Quot.lift Quot.ind
texts-end constant quot-texts
: quot-name ( i -- name ) cells cl cl-quots + @ ;
: names-made ( -- )
  s" Nat" cl cl-nat made  s" Char.ofNat" cl cl-char made
  s" String.ofList" cl cl-string made  s" Eq" cl cl-eq made
  4 0 do i quot-texts texts-at cl cl-quots i cells + made loop ;
: names-free ( -- ) cl cl-nat 8 cells bounds held-all-go ;

\ ---- xt ( x -- ) on each element of an Array, or of a List, while nothing was refused.
: while-ok ( xt x -- xt ) cl-ok? if over execute else drop then ;
: ok-each ( a xt -- ) swap ['] while-ok array-each drop ;
: each-of ( list xt -- ) swap ['] while-ok list-each drop ;

\ ---- The constants, and their marks: met (1), written (2), failed (3 and more).
: const@ ( name -- cinfo true | false ) cl cl-find-xt @ execute ;
: info-name ( cinfo -- name ) cinfo-val val-name ;
\ A ConstantInfo that is the constant of that name.
: named? ( cinfo name -- flag )
  dup name-shaped? 0= if 2drop false exit then over info-name dup name-shaped?
  if name-eq 0<> nip else 2drop drop false then ;
: left-out? ( cinfo -- flag ) dup cinfo-unsafe? swap cinfo-partial? or ;
\ (The axiom of an unsafe or partial constant is unsafe, as Lean's addDecl makes it,
\ AddDecl.lean: the closure then refuses it under a safe constant too.)
: as-axiom ( cinfo -- cinfo' )   \ a new one, the caller's; cinfo is borrowed
  dup cinfo-val val-cval counted axiom-new swap left-out? axiom-marked
  dup kind-axiom cinfo-new swap dec ;
: mark ( cinfo -- u ) 0 cl cl-marks memo-or-0 ;
: mark! ( u cinfo -- ) 0 cl cl-marks memo! ?room ;
lf-bridge set-current
: cl-written? ( cinfo -- flag ) mark 2 = ;
: cl-hold ( cinfo -- ) 2 swap mark! ;
lf-bridge-private set-current
\ (One already written stays so, when a later block names it as its own.)
: met! ( cinfo -- )
  dup cl-written? if drop else 1 over mark! cl cl-open slab-push ?room then ;
: open-last ( -- cinfo ) cl cl-open slab-count 1- cl cl-open slab-at @ ;
\ Written ones leave the open constants from the end: a constant is written after all that
\ were met while it was, so the open ones are few.
: open-closed ( -- )
  begin cl cl-open slab-count while open-last cl-written? while
    cl cl-open slab-pop drop repeat then ;
\ Failure k is the closure's refusal again.
: failed-again ( k -- )
  cl cl-failures slab-at dup failure-status @ cl cl-status !
  dup failure-why @ dup if counted then cl cl-why !
  failure-about @ dup if counted then cl cl-about ! ;
: written! ( cinfo -- )
  dup cl-written? if drop exit then 2 swap mark! 1 cl cl-written +! open-closed ;
\ An unsafe or partial constant is for one that is so itself: Lean's kernel refuses a safe
\ one that uses it, whether or not it was met before.
: may-use? ( cinfo -- flag ) left-out? 0= cl cl-asking @ or ;
: held? ( name -- flag )
  const@ 0= if false exit then
  dup mark 1 3 within if may-use? else drop false then ;
: names? ( list -- flag ) ['] name-shaped? list-of? ;
: listed ( list -- list | 0 )
  dup names? if exit then drop s" list of names" bad-shape 0 ;

\ (What the kernel says of one that it was given has no reason here.)
lf-bridge set-current
: cl-withheld? ( -- flag )
  cl-reason 0<> cl-outcome outcome-invalid = and 0= if false exit then
  cl-culprit dup if const@ if left-out? else false then then ;
: cl-asking! ( flag -- ) cl cl-asking ! ;
lf-bridge-private set-current

\ ---- dumpDeps: the constants an expression uses, in getUsedConstants' order, and the
\ literals' constants (dumpNatDeps, dumpStrDeps) where they are met.
: dep+ ( name w -- )
  over cl cl-pass-xt @ execute if 2drop exit then
  over held? if 2drop exit then dup walk-n @ rot dup inc array-push swap walk-n ! ;
: known+ ( name w -- ) over const@ if drop dep+ else 2drop then ;
: lit-deps ( e w -- )
  swap lit-value obj-tag if cl cl-char @ over known+ cl cl-string @ swap known+
  else cl cl-nat @ swap known+ then ;
: dep-step ( e w -- flag )
  cl-ok? 0= if 2drop false exit then
  over expr-shaped? 0= if 2drop outcome-invalid refused false exit then
  over expr-kind case k-const of swap const-name swap dep+ false endof
    k-lit of lit-deps false endof nip nip true swap endcase ;
: used ( e -- names )
  ['] dep-step walk-new walk-nodes walk-partial mk-empty-array over walk-n ! walk-each ;
lf-bridge set-current
defer cl-dump ( name -- )
lf-bridge-private set-current
\ The constants e uses, but for the names pass ( name -- flag ) is true of, dumped.
: dumped-but ( e pass -- )
  cl cl-pass-xt ! dup object? 0= if drop outcome-invalid refused exit then
  used dup ['] cl-dump ok-each dec ;
: none-pass ( name -- false ) drop false ;
: deps ( e -- ) ['] none-pass dumped-but ;
: listed-own? ( name -- flag ) cl cl-own @ member? ;
lf-bridge set-current
: cl-deps ( e -- ) cl cl-mine-xt @ dumped-but ;
: cl-names ( names -- )
  mk-empty-array swap [: ( a name -- a' )
    dup cl cl-mine-xt @ execute if drop else counted array-push then ;] array-each
  dup ['] cl-dump ok-each dec ;
: cl-mine! ( xt -- ) cl cl-mine-xt ! ;
lf-bridge-private set-current

\ ---- dumpConstant, kind by kind (c a ConstantInfo).
: emit ( i*x n xt -- )
  cl cl-emit-xt @ execute dup ok? 0= cl cl-unit-refused ! refused ;
\ An unsafe or partial definition is checked as a mutual group, as Lean's elaborator gives
\ it (ADR 0027 U2): of itself, or of the definitions that its `all` list names with it, in
\ that order. The list is the file's word and is not believed: each one that it names must
\ be such a definition with the same list, so no two groups overlap, and the kernel then
\ applies Lean's rules for a group.
: loose-defn? ( c -- flag ) dup left-out? swap cinfo-kind kind-defn = and ;
: names-others? ( val -- flag )
  {: val :}  val kind-defn val-all listed dup 0= if exit then
  val val-name over member? swap list-length 1 > and ;
: of-group? ( c -- flag )
  dup loose-defn? if cinfo-val names-others? else drop false then ;
: not-yet ( c-addr u -- ) msg-new outcome-unsupported cl-refuse ;
lf-bridge set-current
: unsafe-eq-text ( -- c-addr u ) s" the quotient over an unsafe 'Eq' is not supported" ;
: same-names? ( list list' -- flag ) ['] name-eq lists= ;
lf-bridge-private set-current
: in-group? ( c first -- flag )   \ of the same safety and list as the group's first
  over loose-defn? 0= if 2drop false exit then
  {: c f :} c cinfo-val kind-defn val-safety f kind-defn val-safety =
  c cinfo-val kind-defn val-all listed dup if f kind-defn val-all same-names? then and ;
: stated? ( cinfo -- flag ) cl cl-stated-xt @ execute ;
: asked-body ( cinfo -- e | 0 )   \ what is asked for beside its type
  dup stated? if drop 0 else dup cinfo-val swap cinfo-kind val-value then ;
: unknown ( name -- ) s" unknown constant " s" " said ;
\ The group of the definition c: each member met before any of them is gone through.
: ungrouped ( name -- )
  s" the constant " s"  is not a definition of the mutual group that names it" said ;
: group-member ( c name -- cinfo | 0 )
  {: c name :}  name const@ 0= if name unknown 0 exit then
  dup c cinfo-val in-group? 0= if drop name ungrouped 0 then ;
: grouped ( vals c name -- vals' c )
  over swap group-member ?dup 0= if exit then
  dup met! cinfo-val counted {: c val :} val array-push c ;
: group-body ( val -- ) dup val-type deps kind-defn val-value ?dup if deps then ;
: group ( c -- )
  mk-empty-array swap dup cinfo-val kind-defn val-all ['] grouped list-each drop
  cl-ok? if dup ['] group-body ok-each then
  cl-ok? if dup 1 ['] bx-group emit then
  cl-ok? if dup [: ( val -- ) val-name const@ if written! then ;] array-each then dec ;
: simple-info ( c -- )
  dup of-group? if group exit then
  dup cinfo-val val-type deps  dup asked-body ?dup if deps then
  cl-ok? if dup 1 ['] bx-cinfo emit cl-ok? if dup written! then then drop ;
\ A constant left out that a safe one uses: Lean's kernel refuses the user.
: withheld ( name -- )
  s" the constant " s"  is unsafe or partial, and a safe constant uses it" said ;
: unfit ( name -- )
  s" the constant " s"  is not of the kind or safety its block needs" said ;
\ (A block's members are all safe or all unsafe, as the constant asked for: dump-asking.)
: fits? ( cinfo kind -- flag )
  over cinfo-kind = swap cinfo-unsafe? cl cl-asking @ = and ;
: of-kind ( name kind -- cinfo | 0 ) {: kind :}
  dup const@ 0= if unknown 0 exit then
  dup kind fits? if nip else drop unfit 0 then ;
: quot-one ( name -- )
  info-quot of-kind ?dup 0= if exit then
  dup met! dup cinfo-val 1 ['] bx-quot emit cl-ok? if written! else drop then ;
\ (An unsafe Eq is right for Lean; LeanForth's kernel has no quotient over a relaxed slot,
\ so that is not supported, and not the import's fault: ADR 0037 Q5.)
: unsafe-eq? ( -- flag ) cl cl-eq @ const@ if cinfo-unsafe? else false then ;
: quot ( c -- )
  drop unsafe-eq? if cl cl-eq @ blame unsafe-eq-text not-yet exit then
  cl cl-eq @ cl-dump 4 0 do cl-ok? 0= ?leave i quot-name quot-one loop ;
: ctor ( c -- )
  cinfo-val ctorv-induct dup name-shaped? if cl-dump exit then
  drop s" constructor" bad-shape ;
: all-dumped ( list -- ) listed ?dup if ['] cl-dump each-of then ;
: rec ( c -- ) cinfo-val recv-all all-dumped ;
\ An inductive block: lean4export's types, constructors and recursors, as Lean Arrays.
: member ( name kind -- val | 0 ) of-kind dup if dup met! cinfo-val dup inc then ;
: pushed ( a x|0 -- a' ) ?dup if array-push then ;
\ The Val of a name of a list, of its kind, pushed on a (when found).
: ctor+ ( a name -- a' ) info-ctor member pushed ;
: rec-val+ ( a name -- a' ) info-rec member pushed ;
: ctors+ ( ctors val -- ctors' ) ind-ctors listed ?dup if ['] ctor+ list-each then ;
: type+ ( types ctors name -- types' ctors' )
  info-induct member ?dup 0= if exit then {: val :}
  swap val array-push swap val ctors+ val val-type deps ;
: types+ ( list -- types ctors ) mk-empty-array mk-empty-array rot ['] type+ list-each ;
: rec-vals ( list -- recs ) mk-empty-array over ['] rec-val+ list-each swap dec ;
: recs-for ( name -- recs | 0 )
  dup cl cl-recs-xt @ execute ?dup if nip rec-vals exit then
  s" the inductive type " s"  has no recursor" said 0 ;
\ Lean's NameSet order: by Name.hash; two of one hash are not ordered here.
: rec-hash ( a-addr -- u ) @ val-name name-hash ;
: hash-at ( recs i -- u ) array-uget-borrowed val-name name-hash ;
: tie? ( recs -- flag )
  false over array-size 1 ?do over i 1- hash-at 2 pick i hash-at = or loop nip ;
: tied ( -- ) s" two recursors of a block have one hash" not-yet ;
: unsorted ( outcome -- )
  s" no room to order a block's recursors" msg-new swap cl-refuse ;
: sorted ( recs -- )
  dup array-size 2 < if drop exit then
  dup dup array-cptr swap array-size cl cl-sorter sort-records dup ok?
  if drop else unsorted drop exit then
  tie? if tied then ;
: member-deps ( val -- ) val-type deps ;
: rules-deps ( val -- )
  recv-rules dup ['] rule-shaped? list-of? 0= if
    drop s" recursor rules" bad-shape exit then
  [: ( rule -- ) rule-rhs deps ;] each-of ;
: val-written ( val -- ) val-name const@ if written! then ;
: all-written ( a -- ) dup ['] val-written ok-each dec ;
: block-out ( types ctors recs -- )
  cl-ok? if 3dup 3 ['] bx-block emit then all-written all-written all-written ;
: whole-block ( c -- )
  dup info-name swap cinfo-val ind-all listed ?dup 0= if drop exit then
  types+ rot recs-for ?dup 0= if dec dec exit then
  dup sorted over ['] member-deps ok-each dup ['] member-deps ok-each
  dup ['] rules-deps ok-each block-out ;
8 ' simple-info xt-table: by-kind
' quot info-quot by-kind xt-table!   ' whole-block info-induct by-kind xt-table!
' ctor info-ctor by-kind xt-table!   ' rec info-rec by-kind xt-table!
\ A constant that was not written, though nothing refused it, is refused itself.
: must-be-written ( cinfo -- )
  dup cl-written? cl-ok? 0= or if drop exit then
  info-name s" the constant " s"  was not written" said ;
: dump-kind ( cinfo -- )
  dup met! dup dup cinfo-kind by-kind xt-table@ execute  dup must-be-written
  cl-ok? if drop else info-name blame then ;
: dump-new ( cinfo -- ) dup cl cl-had-xt @ execute if cl-hold else dump-kind then ;
: dump-info ( cinfo -- )
  dup mark ?dup 0= if dump-new exit then
  3 - dup 0< if 2drop else failed-again info-name blame then ;
\ What it uses, it asks for itself.
: dump-asking ( cinfo -- )
  cl cl-asking @ {: c before :}
  c left-out? cl-asking!  c dump-info  before cl-asking! ;
: (dump) ( name -- )
  cl-ok? 0= if drop exit then
  dup const@ 0= if dup cl cl-bare-xt @ execute if drop else unknown then exit then
  dup may-use? if nip dump-asking else drop withheld then ;
' (dump) is cl-dump

\ ---- A closure's life.
lf-bridge set-current
\ The emit hook of one export: every unit written at once, by the writer already started.
: cl-at-once ( i*x n xt -- outcome ) nip execute lrw-outcome ;
lf-bridge-private set-current
: failure-free ( a-addr -- ) dup failure-why held-go failure-about held-go ;
: failures-free ( -- )
  ['] failure-free cl cl-failures slab-free-each ;
\ The first refusal kept as the newest failure.
: failure+ ( -- )
  cl cl-failures slab-claim-one ?room
  cl-outcome over failure-status !  cl-reason over failure-why !
  cl-culprit swap failure-about !  0 cl cl-why !  0 cl cl-about ! ;
\ A constant met and not written: its mark is the newest failure's, 3 and its number.
: open-mark! ( u a-addr -- ) @ dup mark 1 = if mark! else 2drop then ;
: failed-mark ( a-addr -- ) cl cl-failures slab-count 2 + swap open-mark! ;
\ One met and not written is met no more; its entry stays (cl-new?).
: met-off ( a-addr -- ) 0 swap open-mark! ;
: open-each ( xt -- ) cl cl-open slab-each  cl cl-open slab-clear ;
lf-bridge set-current
: cl-known? ( cinfo -- flag ) mark 0<> ;
: cl-new? ( cinfo -- flag )
  dup 0 cl cl-marks memo-at if drop false else 0 swap mark! true then ;
: cl-done ( -- n ) cl cl-written @ ;
: cl-emit! ( emit -- ) cl cl-emit-xt ! ;
: cl-own-names! ( names -- ) cl cl-own ! ;
: cl-had! ( xt -- ) cl cl-had-xt ! ;
: cl-bare! ( xt -- ) cl cl-bare-xt ! ;
: cl-stated! ( xt -- ) cl cl-stated-xt ! ;
: cl-stated? ( cinfo -- flag ) stated? ;
: cl-again ( -- )
  cl-ok? if exit then
  failure+ ['] failed-mark open-each
  outcome-ok cl cl-status !  false cl cl-unit-refused ! ;
: cl-forget ( -- )
  cl cl-unit-refused @ if cl-again exit then
  cl cl-why held-go  cl cl-about held-go  outcome-ok cl cl-status !
  ['] met-off open-each ;
lf-bridge-private set-current
: sorter-made ( -- )
  1 cells ['] sort-unsigned cl cl-sorter sorter-init drop
  ['] rec-hash cl cl-sorter sorter-key! ;
: stores-made ( -- )
  1 1 cl cl-marks memo-init ?room
  0 cl cl-open cells-zeroed
  /failure cl cl-failures slab-open ?room  sorter-made ;
lf-bridge set-current
: cl-free ( -- )
  cl cl-why held-go cl cl-about held-go names-free failures-free
  cl cl-open slab-free cl cl-marks memo-free ;
' cl-free context-teardown
: cl-start ( find recs emit -- )
  cl-free cl /cl erase cl-emit! cl cl-recs-xt ! cl cl-find-xt !
  0 box cl-own-names! ['] listed-own? cl-mine!
  ['] none-pass cl-had!  ['] none-pass cl-bare!  ['] none-pass cl-stated!
  names-made stores-made ;
bridge-close
base !
