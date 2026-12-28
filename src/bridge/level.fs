\ Levels and names as Lean 4.35.0's C++ compares and simplifies them
\ (kernel/level.cpp 54-150, 189-226; util/name.cpp 191-219). Untrusted.
\
\ level= ( a b -- flag ) operator== on levels: kinds, hashes, then the same
\ object, then by kind (names of param and mvar, depths and children of the
\ others); level-eq ( a b -- u8 ) is lean_level_eq (both borrowed). name<=>
\ ( n1 n2 -- -1|0|1 ) name::cmp: the parts from the root, a string part above a
\ number part, strings by bytes, numbers as Nat, then the shorter first.
\ name= ( n1 n2 -- flag ) Lean's name equality (rt's name-eq). level-lt?
\ ( a b hash? -- flag ) is_lt of two levels (by depth, kind, the hash when
\ hash? is true, then structure); levels-lt? ( as bs hash? -- flag ) of two
\ lists, element by element.
\
\ mk-max ( a b -- l ) and mk-imax ( a b -- l ) Lean's simplifying mk_max and
\ mk_imax (level.cpp 81-123): consume both, give one of them back (the other
\ let go) or a new max or imax; update-max ( l a' b' -- r ) update_max (l
\ itself when both children are its own, else mk-max or mk-imax by l's kind).
\ level-explicit? ( l -- flag ) a succ chain over zero.
\
\ Recursion: each word recurses over the children it compares, as level.cpp
\ does; a level's depth is below 2^24 (level-mk-data).
\
\ Example (with a seed's Lean loaded and bound):
\   0 box expr-mk-bvar ...   \ see tests/bridge/level.fs
\
\ State: none. Requires expr.fs and src/rt.

base @ decimal
require ../lib/xt-table.fs
require ./expr.fs
require ../rt/string.fs
require ../rt/nat.fs
require ../lib/portability.fs

bridge-open
lf-bridge set-current
: name= ( n1 n2 -- flag ) name-eq 0<> ;
\ Whether two names are one but for numbers that Lean counts while it elaborates. A name
\ that a macro or `fun _` makes up is x._@.M.N._hygCtx._hyg.K (Init/Prelude.lean,
\ addMacroScope): K counts the macros expanded so far, a pair of parentheses among them,
\ and N is a hash of the command (Lean/Elab/Command.lean, withInitQuotContext). A name
\ made up from a made-up one has the counts of both:
\ x._@.M.N._hygCtx.K.M.N._hygCtx._hyg.K.
lf-bridge-private set-current
: last-text? ( name c-addr u -- flag )   \ the name's last part is this text
  {: n a u :}  n scalar? if false exit then
  n name-str? if n name-last string-text a u compare 0= else false then ;
: numbered? ( name -- flag ) dup scalar? if drop false else name-str? 0= then ;
: prefix-of ( name -- name' ) 0 ctor-get ;
: unnumbered ( name -- name' ) begin dup numbered? while prefix-of repeat ;
: made-up? ( name -- flag ) unnumbered s" _hyg" last-text? ;   \ Lean's hasMacroScopes
: count? ( name -- flag )   \ its last part is a K
  unnumbered dup s" _hyg" last-text? swap s" _hygCtx" last-text? or ;
defer but-numbers? ( n1 n2 hash? -- flag )   \ hash?: `_hygCtx` stands behind them
: texts-alike? ( n1 n2 -- flag )
  2dup ['] name-last 2each string-eq 0= if 2drop false exit then
  dup s" _hygCtx" last-text? {: hash? :}  ['] prefix-of 2each hash? but-numbers? ;
: numbers-alike? ( n1 n2 hash? -- flag )
  over count? or 0= if 2dup ['] name-last 2each nat-eq 0= if 2drop false exit then then
  ['] prefix-of 2each false but-numbers? ;
: one-sort? ( n1 n2 -- flag )   \ both end in a text, or both in a number
  2dup scalar? swap scalar? or if 2drop false else ['] name-str? 2each = then ;
:noname ( n1 n2 hash? -- flag )
  {: n1 n2 hash? :}  n1 n2 name-eq if true exit then
  n1 n2 one-sort? 0= if false exit then
  n1 n2  n1 name-str? if texts-alike? else hash? numbers-alike? then ; is but-numbers?
lf-bridge set-current
: like-name? ( n1 n2 -- flag )
  2dup name-eq if 2drop true exit then
  2dup ['] made-up? 2each and if false but-numbers? else 2drop false then ;
\ A Name among those of a List.
: member? ( name list -- flag )
  [: ( name x -- name flag ) over name= ;] list-first nip ;
lf-bridge-private set-current
\ ---- names
: name-len ( n -- k )
  0 swap begin dup scalar? 0= while 0 ctor-get swap 1+ swap repeat drop ;
: prefixes ( n k -- n' ) 0 ?do 0 ctor-get loop ;
lf-bridge set-current
\ -1, 0 or 1 as x is below, neither or above y by xt ( x y -- flag ), a strict order.
: by-lt ( x y xt -- -1|0|1 ) {: x y xt :}
  x y xt execute if -1 exit then  y x xt execute 1 and ;
lf-bridge-private set-current
: str-lt ( s1 s2 -- flag ) string-lt ;
: num-lt ( x y -- flag ) nat-lt ;
\ Two last parts of one kind: strings by bytes, numbers as Nat.
: part<=> ( n1 n2 -- r )
  over ptr-tag >r 1 ctor-get swap 1 ctor-get swap
  r> 1 = if ['] str-lt else ['] num-lt then by-lt ;
\ The last parts: of two kinds, the string part is the larger.
: last<=> ( n1 n2 -- r )
  over ptr-tag over ptr-tag 2dup = if 2drop part<=> exit then
  drop 1 = nip nip if 1 else -1 then ;
\ Two names of one length, from the root.
: same-len<=> ( n1 n2 -- r )
  dup scalar? if 2drop 0 exit then
  2dup 0 ctor-get swap 0 ctor-get swap recurse ?dup if nip nip exit then last<=> ;
lf-bridge set-current
: name<=> ( n1 n2 -- -1|0|1 ) {: n1 n2 :}  n1 name-len n2 name-len {: k1 k2 :}
  n1 k1 k2 min k1 swap - prefixes  n2 k1 k2 min k2 swap - prefixes  same-len<=>
  ?dup if exit then  k1 k2 - signum ;
: name< ( n1 n2 -- flag ) name<=> 0< ;

\ ---- equality
: level-id ( l -- n ) 0 ctor-get ;   \ a param's or an mvar's name
lf-bridge-private set-current
: depths= ( a b -- flag ) level-depth swap level-depth = ;
: zero= ( a b -- flag ) 2drop true ;
: id= ( a b -- flag ) ['] level-id 2each name= ;
6 ' zero= xt-table: eq-by-kind
lf-bridge set-current
: level= ( a b -- flag )
  2dup level-kind swap level-kind <> if 2drop false exit then
  2dup level-hash swap level-hash <> if 2drop false exit then
  2dup = if 2drop true exit then
  over level-kind eq-by-kind xt-table@ execute ;
lf-rt set-current
: level-eq ( a b -- u8 ) level= 1 and ;
lf-bridge set-current
lf-bridge-private set-current
: succ= ( a b -- flag ) 2dup depths= 0= if 2drop false exit then
  level-arg swap level-arg level= ;
: max= ( a b -- flag ) 2dup depths= 0= if 2drop false exit then
  2dup level-arg swap level-arg level= 0= if 2drop false exit then
  level-rhs swap level-rhs level= ;
' succ= 1 eq-by-kind xt-table!  ' max= 2 eq-by-kind xt-table!
' max= 3 eq-by-kind xt-table!
' id= 4 eq-by-kind xt-table!    ' id= 5 eq-by-kind xt-table!

\ ---- simplification
: zero? ( l -- flag ) level-kind 0= ;
: succ? ( l -- flag ) level-kind 1 = ;
: max? ( l -- flag ) level-kind 2 = ;
: one? ( l -- flag ) dup succ? if level-arg zero? else drop false then ;
\ The level under its succs, and their count.
: offset ( l -- l' k ) 0 begin over succ? while swap level-arg swap 1+ repeat ;
: not-zero? ( l -- flag )
  dup level-kind dup 1 = if 2drop true exit then
  dup 3 = if drop level-rhs recurse exit then
  2 = if dup level-arg recurse if drop true else level-rhs recurse then exit then
  drop false ;
: first ( a b -- a ) dec ;
: second ( a b -- b ) swap dec ;
\ b is max x y with a one of x and y.
: holds? ( a b -- flag ) dup max? 0= if 2drop false exit then
  2dup level-arg level= if 2drop true exit then level-rhs level= ;
: offsets-max ( a b -- l )
  over offset >r over offset >r level= r> r> rot
  if < if first else second then exit then 2drop level-mk-max ;
lf-bridge set-current
: level-explicit? ( l -- flag ) offset drop zero? ;
\ A 1:1 transcription of level.cpp's if-chain of 7 cases (mk_max).
: mk-max ( a b -- l )
  over level-explicit? over level-explicit? and
  if over level-depth over level-depth < if second else first then exit then
  2dup level= if first exit then
  over zero? if second exit then  dup zero? if first exit then
  2dup holds? if second exit then  2dup swap holds? if first exit then
  offsets-max ;
: mk-imax ( a b -- l )
  dup not-zero? if mk-max exit then  dup zero? if second exit then
  over dup zero? swap one? or if second exit then
  2dup level= if first exit then level-mk-imax ;
: update-max ( l a' b' -- r ) {: l a b :}
  a l level-arg = b l level-rhs = and if a dec b dec l dup inc exit then
  a b l max? if mk-max else mk-imax then ;

\ ---- order
lf-bridge-private set-current
defer lt-rec ( a b hash? -- flag )
: lt-children ( a b hash? -- flag )
  >r over succ? if level-arg swap level-arg swap r> lt-rec exit then
  2dup level-arg swap level-arg swap level= 0= if
    level-arg swap level-arg swap r> lt-rec exit then
  level-rhs swap level-rhs swap r> lt-rec ;
\ is_lt's tests before the structure: -1 a below, 1 above, 0 undecided.
: lt-depth ( a b -- r ) level-depth swap level-depth swap - signum ;
: lt-kind ( a b -- r ) level-kind swap level-kind swap - signum ;
: lt-hash ( a b hash? -- r )
  if level-hash swap level-hash swap - signum else 2drop 0 then ;
lf-bridge set-current
lf-bridge-private set-current
: level-tests ( a b hash? -- n ) {: a b h :}
  a b lt-depth ?dup if exit then  a b lt-kind ?dup if exit then  a b h lt-hash ;
lf-bridge set-current
: level-lt? ( a b hash? -- flag )
  >r 2dup = if 2drop r> drop false exit then
  2dup r@ level-tests ?dup if nip nip r> drop 0< exit then
  2dup level= if 2drop r> drop false exit then
  over level-kind 4 < if r> lt-children exit then  r> drop ['] level-id 2each name< ;
: levels-lt? ( as bs hash? -- flag ) {: h :}
  begin over scalar? if nip scalar? 0= exit then  dup scalar? if 2drop false exit then
    over hd over hd level= while ['] tl 2each repeat  ['] hd 2each h level-lt? ;
' level-lt? is lt-rec
bridge-close
base !
