\ The constants that only a LeanForth text has, beside those that only Lean's module
\ has: which are one but for the number that Lean made from the command's characters
\ (renamed.fs). A class of its own in elab --compare, for a text only, by the owner's
\ yes of 2026-12-31 (docs/design/LEANFORTH_PROGRAMS.md, section 11). Untrusted, as
\ compare.fs.
\
\ What must hold for two constants to be of this class:
\   1. one renaming serves the whole file: each number N of the text's names goes with
\      one of the module's, both ways, and a number that both have goes with itself;
\   2. a command goes with exactly one: where two could be the one, each is `different`;
\   3. all else is equal exactly under that renaming: kind, universe parameters, type,
\      value, flags, the names of variables, and names that are written out as data. (Lean
\      makes up more numbers for the variables inside a command: those too go together one
\      to one, but in names of variables alone, renamed.fs's variable-renamed?);
\   4. so is what `initialize` leaves, the whole list in its order: which program fills
\      which constant;
\   5. both names are made up. One that a person wrote is never renamed.
\ Where 3 or 4 fails for the renaming that was found, nothing is of this class.
\
\ Words (lf-bridge):
\   compare-renamed ( entries | 0 -- )  after compare.fs's compare-with or compare-data
\       (or units-compare.fs's units-compare-with, before units-let-go)
\       has answered true: entries are the file's own (inits.fs, borrowed). What was
\       cmp-here is cmp-renamed, cmp-different or cmp-here; its partner is no more
\       cmp-lean. With 0 on either side nothing changes. Then compared-inits says whether
\       the entries are the module's, all of them in their order, under the renaming
\
\ Cost: each command of the one side is held against each of the other, by its names
\ first. State: one record in the context, empty between two calls.

base @ decimal
require ./compare.fs
require ./units-compare.fs

bridge-open
lf-bridge-private set-current
begin-structure /pg
  field: pg-inits           \ the file's own entries (borrowed)
  /slab +field pg-own       \ the numbers of the commands that only the file has
  /slab +field pg-lean      \ and only the module
  /slab +field pg-maybe     \ which could be one: k of the one, k of the other
  field: pg-good            \ true: the renaming holds of all
end-structure
/pg context-record: pg
: pairing-free ( -- )
  pg pg-own slab-free  pg pg-lean slab-free  pg pg-maybe slab-free  pg /pg erase ;
' pairing-free context-teardown
begin-structure /maybe   \ as 2! lays them
  field: maybe-lean  field: maybe-own
end-structure

\ ---- The commands, by their numbers.
: lone-ones ( leans? -- lones ) 1 and cells cp cp-alone + @ ;
: of-command? ( name nat -- flag )
  swap command-number dup if nat-eq 0<> else nip then ;
: number-at? ( nat slab k -- nat slab flag )
  {: n s k :}  n s  n k s slab-at @ nat-eq 0<> ;
: number-known? ( nat slab -- flag ) dup slab-count ['] number-at? any? nip nip ;
: number-noted+ ( slab lone -- slab )
  over swap lone-name command-number {: s n :}
  n if n s number-known? 0= if n s slab-push ?room then then ;
: commands-noted ( leans? slab -- )
  cell over slab-open ?room  swap lone-ones ['] number-noted+ array-each drop ;
: members# ( nat leans? -- n )   \ the constants of a command
  0 -rot lone-ones [: ( n nat lone -- n' nat )
    lone-name over of-command? if swap 1+ swap then ;] array-each drop ;

\ ---- Whether two constants, two entries, two commands are one under the renaming.
\ (One answer for objects and for lines: these kinds, no type or what comes with it.)
: simple-pair? ( c1 c2 -- flag ) [: cinfo-kind kind-opaque 1+ u< ;] 2each and ;
: objects-renamed? ( c1 c2 -- flag )
  2dup simple-pair? 0= if 2drop false exit then
  ['] name-renamed? cp cp-names !  ['] expr-renamed same?  0 cp cp-names ! ;
: renamed-same? ( own lean -- flag )   \ own: the text's, an object or a place in lines
  ['] lone-what 2each  over scalar?
  if swap unbox swap lined-renamed? else objects-renamed? then ;
: partner? ( own lean -- flag )
  2dup ['] lone-name 2each name-renamed? if renamed-same? else 2drop false then ;
: partner-in ( own lean -- own lean | own 0 ) 2dup partner? 0<> and ;
: has-partner? ( own -- flag ) true lone-ones ['] partner-in array-first nip 0<> ;
: lone-member ( nat own -- nat flag )   \ of that command, and none is its partner
  2dup lone-name swap of-command? if has-partner? 0= else drop false then ;
: members-paired? ( own# lean# -- flag )   \ by their numbers
  over swap true members# swap false members# <> if drop false exit then
  false lone-ones ['] lone-member array-first nip 0= ;

: entry-of? ( entry nat -- flag )   \ it names a constant of that command
  {: n :}  init-names n of-command? swap n of-command? or ;
: entry-renamed? ( entry1 entry2 -- flag )
  >r init-names r> init-names {: a b c d :}
  a c name-renamed? if b d name-renamed? else false then ;
: entry-kept+ ( n nat entry -- n' nat ) over entry-of? if swap 1+ swap then ;
: entries# ( nat entries -- n ) 0 -rot ['] entry-kept+ inits-each drop ;
: also+ ( entry flag entry2 -- entry flag' )
  {: e f e2 :}  e  f if true else e e2 entry-renamed? then ;
: entry-there? ( entry -- flag ) false cp cp-inits @ ['] also+ inits-each nip ;
: entry-lacks+ ( nat flag entry -- nat flag' )
  {: n f e :}  n  f e n entry-of? if e entry-there? 0= or then ;
: entries-paired? ( own# lean# -- flag )
  cp cp-inits @ entries# over pg pg-inits @ entries# <> if drop false exit then
  false pg pg-inits @ ['] entry-lacks+ inits-each nip 0= ;
: commands-alike? ( own# lean# -- flag )
  {: n m :}  n m members-paired? if n m entries-paired? else false then ;
: could-be-one? ( own# lean# -- flag )   \ with no other command asked
  renaming# {: n m k :}
  n m goes+ if n m commands-alike? else false then  k renaming-cut ;

\ ---- Which goes with which.
: own-number ( i -- nat ) pg pg-own slab-at @ ;
: lean-number ( j -- nat ) pg pg-lean slab-at @ ;
: ?maybe+ ( i j -- )
  2dup lean-number swap own-number swap could-be-one?
  if pg pg-maybe slab-2push ?room else 2drop then ;
: maybes-found ( -- )
  pg pg-own slab-count 0 ?do pg pg-lean slab-count 0 ?do j i ?maybe+ loop loop ;
: maybe@ ( k -- i j ) pg pg-maybe slab-at dup maybe-own @ swap maybe-lean @ ;
: rival? ( k k' -- k flag )   \ another pair, with one command of the k-th
  2dup = if drop false exit then
  over maybe@ rot maybe@ rot = >r = r> or ;
: only-maybe? ( k -- flag ) pg pg-maybe slab-count ['] rival? any? nip 0= ;
: each-only ( xt -- )   \ xt ( i j -- )
  pg pg-maybe slab-count 0 ?do i only-maybe? if i maybe@ 2 pick execute then loop drop ;
: bad-pairing ( -- ) false pg pg-good ! ;
: pair-goes ( i j -- ) lean-number swap own-number swap goes+ 0= if bad-pairing then ;
: ?pair-holds ( i j -- )
  lean-number swap own-number swap members-paired? 0= if bad-pairing then ;
: entries-one? ( a1 a2 -- flag ) ['] entry-renamed? arrays-alike? ;
: one-list? ( entries1 entries2 -- flag )   \ for init, and for builtin_init
  ['] entries-one? arrays-alike? ;
: pairing-judged ( -- )   \ strictly, with the whole renaming
  true pg pg-good !  ['] pair-goes each-only  ['] ?pair-holds each-only
  pg pg-inits @ cp cp-inits @ one-list? 0= if bad-pairing then ;

\ ---- What each of those constants is now.
0 constant state-none   1 constant state-rivals   2 constant state-one
: own-maybe? ( i k -- i flag ) maybe@ drop over = ;
: lean-maybe? ( j k -- j flag ) maybe@ nip over = ;
: maybe-of ( number-of-command xt -- state )   \ xt: own-maybe? or lean-maybe?
  pg pg-maybe slab-count swap find-index 0= if state-none exit then
  only-maybe? pg pg-good @ and if state-one else state-rivals then ;
: place-of-number ( nat slab -- k )   \ it is there
  dup slab-count ['] number-at? find-index if nip then ;
: command-state ( lone slab xt -- state )
  {: s xt :}  lone-name command-number dup if s place-of-number xt maybe-of then ;
: own-how ( state -- how )
  case state-none of cmp-here endof  state-one of cmp-renamed endof
    cmp-different swap endcase ;
: own-again ( own -- )
  dup pg pg-own ['] own-maybe? command-state own-how lone-tally ;
: leans-again ( lean -- )
  dup pg pg-lean ['] lean-maybe? command-state
  state-one = if drop else cmp-lean lone-tally then ;
: retallied ( -- )
  2 0 do cmp-here i tally-emptied  cmp-lean i tally-emptied loop
  false lone-ones ['] own-again array-each  true lone-ones ['] leans-again array-each ;
: pairing-begun ( entries -- )
  pairing-free  pg pg-inits !
  false pg pg-own commands-noted  true pg pg-lean commands-noted
  /maybe pg pg-maybe slab-open ?room ;
: inits-how ( entries | 0 -- how )
  cp cp-inits @  2dup 0= swap 0= or if 2drop inits-unread exit then
  one-list? if inits-one else inits-other then ;
: ?pairing ( entries | 0 -- )
  dup 0<> cp cp-inits @ 0<> and leans-own? and 0= if drop exit then
  pairing-begun  ['] maybes-found loosely  pairing-judged  retallied
  pairing-free  staged-free ;
lf-bridge set-current
: compare-renamed ( entries | 0 -- ) dup ?pairing  inits-how cp cp-inits-how ! ;
bridge-close
base !
