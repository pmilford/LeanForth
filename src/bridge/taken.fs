\ Which slots of the library's session a file takes over (ADR 0025, "Stage B", B-e, B-f):
\ in a copy of the library process that goes on in its session (session.fs's ks-go-on),
\ the constants that the file needs are looked for among those accepted before. A
\ step of the session (a declaration, or an inductive block whole; the base is one) may be
\ taken only when the caller says yes to each of its slots, and each step that one of them
\ uses, or that the kernel looked up while it checked them, may be taken too. On the trust
\ boundary: a slot that is wrongly taken is found by nothing after this; one too few is
\ (the kernel then misses a constant, or does not admit the set).
\
\ Words (lf-bridge):
\   taking ( ask -- )  nothing asked yet; ask ( d -- flag ): slot d itself may be taken
\   base-may? ( -- flag )  the base may be used: Eq and the quotient, if they are the
\       file's own; or a session's own base (a build's), which holds one definition
\       whose name no file can write, so that nothing of a file rests on it or is taken
\       for it (Eq and the quotient are steps there, each asked like any other)
\   take? ( cinfo -- flag )  closure.fs's hook (cl-had!): the constant has a slot whose
\       step may be taken; then it is, with all it rests on
\   taken-listed ( -- )  every step taken so far given to the session (ks-take), in slot
\       order, and their constants with those of the base known by name (ks-library-of);
\       from then on take? is true of these alone
\   taking-free ( -- )
\
\ Example (bridge/units-check.fs):
\   ks-go-on  ' slot-means? taking
\   false ' take? ks-closure  ... taken-listed ks-set-ready .  true ' take? ks-closure ...
\
\ State: one context record, tk. Recursion: a step asks those it uses, on the return
\ stack, as deep as the longest chain of dependencies (a few hundred in Mathlib).
base @ decimal
require ../lib/slab.fs
require ./session.fs
require ./settled.fs    \ slot-lean-name

bridge-open
lf-bridge-private set-current
\ What is known of a step.
0 constant step-unasked   1 constant step-asking   2 constant step-may
3 constant step-may-not   4 constant step-in-use
begin-structure /tk
  field: tk-ask
  field: tk-listed          \ true: the session has the list
  /slab +field tk-steps     \ by a step's first slot: the above
end-structure
/tk context-record: tk
: step-state ( first -- a-addr ) tk tk-steps slab-at ;
: step-of ( d -- first ) dup kss-base# < if drop 0 else lf-env-first-of then ;
\ xt ( i*x d -- j*x ) on each slot of a step.
: base-each ( i*x xt -- j*x ) {: xt :} kss-base# 0 ?do i xt execute loop ;
: step-each ( i*x first xt -- j*x ) over if ks-block-each else nip base-each then ;
\ xt ( i*x first -- j*x ) on each step that slot d uses or was looked up for it.
: steps-under ( i*x d xt -- j*x ) {: d xt :} d xt ks-deps d xt ks-looked ;

\ (A step that is being asked is met again only by itself: a slot uses earlier ones.)
defer step-may? ( first -- flag )
: use-may? ( flag d -- flag' ) over if nip step-of step-may? else drop then ;
: slot-may? ( flag d -- flag' )
  over 0= if drop exit then
  dup tk tk-ask @ execute if ['] use-may? steps-under else 2drop false then ;
: step-asked ( first -- flag )
  step-asking over step-state !  true over ['] slot-may? step-each
  dup if step-may else step-may-not then rot step-state ! ;
:noname ( first -- flag )
  dup step-state @ dup step-unasked = if drop step-asked else nip step-may-not <> then ;
is step-may?
defer step-take ( first -- )
: use-take ( d -- ) step-of step-take ;
: slot-take ( d -- ) ['] use-take steps-under ;
:noname ( first -- )
  dup step-state @ step-in-use = if drop exit then
  step-in-use over step-state !  ['] slot-take step-each ;
is step-take
: known-by-slot ( d -- )
  slot-lean-name dup ks-step-before if drop ks-taken! then dec ;
: taken-one ( d -- )
  dup step-of step-state @ step-in-use = if dup ks-take known-by-slot else drop then ;
: may-take? ( first -- flag )
  tk tk-listed @ if step-state @ step-in-use = else step-may? then ;
lf-bridge set-current
: taking-free ( -- ) tk tk-steps slab-free  tk /tk erase ;
' taking-free context-teardown
: taking ( ask -- )
  false tk tk-listed !  lf-input-count tk tk-steps cells-zeroed  tk tk-ask ! ;
: base-may? ( -- flag ) ks-own-base? if true else 0 step-may? then ;
: take? ( cinfo -- flag )
  info-name ks-step-before 0= if false exit then nip
  dup may-take? if step-take true else drop false then ;
: taken-listed ( -- )
  kss-base# 0 ?do i known-by-slot loop
  lf-input-count kss-base# ?do i taken-one loop  true tk tk-listed ! ;
bridge-close
base !
