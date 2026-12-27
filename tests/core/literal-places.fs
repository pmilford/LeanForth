\ A check's literals by their limbs (src/core/literals.fs lf-lit-table), and what
\ m_whnf_core keeps (src/kernel/caches.fs lf-cwc-keeps?), word by word: what the
\ differential files cannot see, as it moves places and entries, not verdicts.
\ Test-only; nothing here accepts a theorem.
include ../support/tester.fs
include ../support/checks.fs
include ../support/heap-watch.fs
require ../support/first-checker-driver.fs
decimal
2000000 lf-term-capacity! drop
lf-lit-forget
create A 4 cells allot  create B 4 cells allot
: lit ( addr n -- node ) lf-hterm-lit must drop ;
: a1 ( x -- addr n ) A ! A 1 ;
: a2 ( x y -- addr n ) A cell+ ! A ! A 2 ;
: b2 ( x y -- addr n ) B cell+ ! B ! B 2 ;
: units ( -- n ) lf-lit-limbs slab-count ;
\ Units claimed by xt.
: claimed ( i*x xt -- j*x n ) units >r execute units r> - ;
: back ( n -- ) lf-lit-limbs slab-cut ;

\ One place: the same node, no second unit; 0 has none and no entry.
T{ 5 a1 lit 5 a1 ' lit claimed -rot = -> 0 true }T
T{ 3 4 a2 lit 3 4 b2 ' lit claimed -rot = -> 0 true }T
T{ 5 a1 lit 3 4 a2 lit = -> false }T
T{ lf-lit-entries A 0 ' lit claimed nip lf-lit-entries rot - -> 0 0 }T
T{ -1 a1 lit lf-lit-vector swap @ -> 1 -1 }T

\ Two numbers of two limbs with one hash are two nodes, and each reads back.
: fnv1 ( x -- h ) 0 swap fnv-step ;
: twin ( x y x' -- y' ) fnv1 >r swap fnv1 xor r> xor ;
12345 678 999 twin constant twin-y
T{ 12345 678 a2 lf-lit-key 999 twin-y b2 lf-lit-key d= -> true }T
T{ 12345 678 a2 lit lf-lit-vector drop @ 999 twin-y b2 lit lf-lit-vector drop @ -> 12345 999 }T
\ The count is in the key: a one-limb number whose limb is the hash of a
\ two-limb one takes no entry from it.
12345 678 a2 lf-lit-key drop constant hash-limb
T{ lf-lit-forget 12345 678 a2 lit hash-limb a1 lit = -> false }T
T{ :noname 20 0 do 12345 678 a2 lit hash-limb a1 lit 2drop loop ; claimed -> 0 }T

\ A place given back: refused past the end, by one limb or by all; refused
\ when another number lies there; entered again at the next place.
variable at
: place ( -- n ) units at ! at @ ;
T{ lf-lit-forget place 70 a1 lit drop back 70 a1 lf-lit-find -> false }T
T{ 70 a1 at @ lf-lit-at? -> false }T
T{ place 80 81 a2 lit drop 1+ back 80 81 a2 lf-lit-find -> false }T   \ one limb left
T{ at @ back 80 81 a2 at @ lf-lit-at? -> false }T
T{ place 90 a1 lit drop back 91 a1 lit drop 90 a1 lf-lit-find -> false }T
T{ 90 a1 ' lit claimed nip  90 a1 ' lit claimed nip -> 1 0 }T   \ the stale entry written over
T{ place 90 91 a2 lit drop back 90 92 a2 lit drop 90 91 a2 lf-lit-find -> false }T
\ No place at all.
T{ 90 a1 -1 lf-lit-at? 90 a1 max-n negate lf-lit-at? 90 a1 max-n lf-lit-at? -> false false false }T

\ A place and a count whose sum is past the largest cell; a top limb of 0, which is not
\ entered in the table either.
T{ max-n 1 0 lf-lit-check  1 max-n 0 lf-lit-check -> outcome-invalid outcome-invalid }T
T{ lf-lit-forget units 0 a1 lf-lit-kept 2drop 1 0 lf-lit-check lf-lit-entries
   -> outcome-invalid 0 }T
\ A context freed gives back its table's blocks.
variable held
: ctx-blocks ( -- n )
  live-blocks @ held !  lf-context @ context-new throw dup context-use
  lf-lit-forget 5 a1 lf-hterm-lit if 2drop then
  swap context-use context-free throw  live-blocks @ held @ - ;
T{ ctx-blocks -> 0 }T

\ Random numbers, the slab cut back at random: each literal reads back.
variable seed 77 seed !
: rnd ( n -- r ) seed @ 1103515245 * 12345 + dup seed ! 16 rshift 32767 and swap mod ;
create M 4 cells allot  variable m#
: number ( -- ) 3 rnd 1+ dup m# ! 0 ?do 3 rnd M i cells + ! loop
  M m# @ 1- cells + dup @ 0= if 1 swap ! else drop then ;
: right? ( node -- flag )
  lf-lit-vector dup m# @ = if M swap lf-lit-limbs= else 2drop false then ;
: spell ( -- flag )
  units true 20 0 do number M m# @ lit right? and loop
  swap units over - 1+ rnd + back ;
: spells ( n -- flag ) true swap 0 do spell and loop ;
T{ 2000 spells -> true }T

\ The importer keeps a place of its own for each literal it reads.
T{ lf-lit-forget 1234 a1 lit drop s" 1234" ' lf-lit-decimal claimed 2swap 2drop -> true 1 }T
\ The audit enters a sound leaf, once, and no other.
T{ lf-lit-forget units 1 0 lf-lit-check drop lf-lit-entries -> 0 }T
T{ units 1 0 lf-lit-check -> outcome-invalid }T
T{ -1 1 0 lf-lit-check lf-lit-entries -> outcome-invalid 0 }T
T{ units 1- 1 0 lf-lit-check lf-lit-entries -> outcome-ok 1 }T
T{ units 1- 1 0 lf-lit-check lf-lit-entries -> outcome-ok 1 }T
T{ 1234 a1 ' lit claimed nip lf-lit-entries -> 0 1 }T

\ A number computed before the audit reaches an input literal of it keeps its place.
T{ lf-lit-forget 4444 a1 lit s" 4444" lf-lit-decimal drop 0 lf-lit-check drop 4444 a1 lit = -> true }T

\ A check begins with an empty table, whether or not it goes on.
T{ 4445 a1 lit drop lf-lit-entries 0= lf-check-begin lf-lit-entries -> false outcome-invalid 0 }T

\ Counted and charged: an entry is 8 cells of the check's scratch; with one
\ byte less than limb, entry and node take, the limit is passed.
lf-meter-entry-bytes lf-meter-term-bytes + 1 cells + constant need
T{ lf-lit-forget lf-check-scratch 4321 a1 lit drop lf-check-scratch swap - -> need }T
: passed? ( x room -- flag )
  lf-lit-forget lf-check-scratch + lf-meter-limit! lf-meter-start
  a1 lf-hterm-lit if 2drop then lf-meter-passed? lf-meter-stop 0 lf-meter-limit! ;
T{ 5678 need passed? 5679 need 1- passed? -> false true }T

\ The heap refusing the k-th allocation while a new table and 3,000 literals
\ are made: a literal is refused (its limbs have no room) or right, and
\ with nothing refused any more every one is made and right.
: nth! ( i -- ) dup 1 and 1+ m# !  7000 + dup M ! M cell+ ! ;
: made? ( i -- flag ) nth! M m# @ lf-hterm-lit if drop right? else true then ;
: all-made? ( -- flag ) true 3000 0 do i made? and loop ;
: all-right? ( -- flag )
  true 3000 0 do i nth! M m# @ lf-hterm-lit if drop right? else false then and loop ;
units value units0
: round ( k -- ok? reached? )
  units0 back lf-lit-table memo-free heap-refusals !
  lf-lit-forget all-made? heap-refusals @ 0= 0 heap-refusals ! swap all-right? and swap ;
: sweep ( -- rounds ok? )
  0 true begin over 1+ round >r and swap r> if 1+ swap true else swap false then while repeat ;
T{ units to units0 sweep swap dup . .( refusals tried) cr 5 > -> true true }T
\ Every allocation refused, one literal after another (review M3: above, the
\ next claim makes good a refused one): once the slab has no room left, a
\ literal is refused, and none ever takes another number's place.
variable refused  variable wrong
: starved ( i -- )
  nth! 1 heap-refusals ! M m# @ lf-hterm-lit 0 heap-refusals !
  if drop right? 0= if 1 wrong +! then else 1 refused +! then ;
: starve ( n -- ) units0 back lf-lit-table memo-free lf-lit-forget 0 do i starved loop ;
T{ 20000 starve wrong @ refused @ 1000 > -> 0 true }T

\ What m_whnf_core keeps (type_checker.cpp 491-549).
create cache-mark /lf-scratch allot
T{ cache-mark lf-scratch-mark -> outcome-ok }T
: srt ( -- node ) lf-level-tag-zero 0 0 lf-level-add must lf-term-symbolic-sort must ;
: bv ( i -- node ) lf-term-bvar must ;
: app ( f a -- node ) lf-term-app must ;
: prj ( e -- node ) 0 0 lf-proj-of ok? must ;
srt constant s  s srt 0 bv lf-term-lam must lf-term-lam must constant f
srt lf-lctx-local ok? must constant x   srt s lf-lctx-let ok? must constant v
s v lf-cwc-keeps? s x prj lf-cwc-keeps? constant kp constant kv
T{ kv kp -> false true }T                                       \ let variable; projection
T{ x prj dup lf-cwc-keeps? -> true }T                           \ stuck projection
T{ s f s app lf-cwc-keeps? -> true }T                           \ beta
T{ s x prj s app lf-cwc-keeps?  x prj s app dup lf-cwc-keeps? -> true false }T
T{ x s app dup lf-cwc-keeps? -> false }T                        \ stuck application
\ An application of a constant: only a recursor or quotient rule can have
\ changed it, and Lean returns that result without keeping it (533).
fc-case constant-head
fc-decl before def safe unf 0 TYPE P S z S z VALUE L S z P V 0 V 1
fc-decl check def safe probe 0 TYPE S s z VALUE A C unf 0 S z
lf-input-end ok? must
: value-of ( d -- node ) lf-input-decl lf-idecl-value @ ;
T{ 0 value-of 1 value-of lf-cwc-keeps?  1 value-of dup lf-cwc-keeps? -> false false }T
cases-done
bye
