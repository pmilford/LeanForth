\ Equal objects made one object: lean_sharecommon_quick (Lean 4.35.0,
\ src/runtime/sharecommon.cpp 285-478, sharecommon_quick_fn), group 10 of the runtime
\ (docs/development/RUNTIME.md). Lean's elaborator asks for it on the types and values of
\ each group of definitions before the kernel gets them (shareCommonPreDefs) and on a
\ goal's context (instantiateMVarDeclMVars). As a function of values it is the identity:
\ only what looks at addresses can tell. The writer of module files does: it keeps big
\ numbers apart, and what holds them, unless they are one object in memory. Untrusted.
\
\ sharecommon-quick ( a -- r ) (a borrowed, r new): an object equal to a in which no two
\ constructors, arrays, scalar arrays, strings or big numbers are equal and not the same
\ object. What else it reaches (closures, thunks, tasks, references) is a's own. As in the
\ C++, which compares their capacities too, two equal strings or scalar arrays of other
\ capacity stay two, and so does a big number of a module file beside the heap's. Not
\ here: ShareCommon.State.shareCommon, with a state from call to call, which of Lean's own
\ code only bv_decide calls: externs.fs's state-sharecommon, which shares nothing.
\
\ The method (the C++'s). Children first: a constructor or array is copied with its
\ children shared; when an equal one was met before, that one is taken and the copy let
\ go. As the children are shared already, equal means the same bytes after the header (a
\ string's or number's own bytes too), with the same tag and number of fields. An object
\ with more than one user is remembered by its address, so that a tree with sharing is
\ walked once. What is met is not counted: a keeps its parts, and r holds every object
\ that is made here. It recurses, as the C++ does; a term too deep for the return stack is
\ a THROW of its overflow, which the elaborator's callers take as deep recursion.
\
\ State: one context record, sharer, empty between calls (a call that was thrown out of is
\ cleared by the next). Requires region-write.fs (write-bytes), memo.fs, htab.fs, slab.fs
\ and hash64.fs. Example:
\   : two ( -- a ) s" x" mk-string s" x" mk-string 0 ctor-2 ;
\   two sharecommon-quick dup 0 ctor-get swap 1 ctor-get = .   \ prints: -1

base @ decimal
require ./region-write.fs
require ../lib/context.fs

rt-open
lf-rt-private set-current
begin-structure /sharer
  /htab +field sh-set       \ first (its hooks are given it): the objects made, by content
  /slab +field sh-objects   \ the same in order: entry n of sh-set is the n-th
  /memo +field sh-cache     \ the address of an object with more users -> what it became
  /htab-hooks +field sh-hooks   \ those of sh-set
end-structure
/sharer context-record: sharer

\ ---- An object's content: its tag and number of fields, and the bytes after the header
: content ( o -- addr u ) dup cell+ swap write-bytes cell - ;
\ (The C++ compares lean_object_data_byte_size too: 24 for a big number of the heap,
\ without its digits, and with them for one of a module file, which is so never the same
\ object as one of the heap. nat.fs gives the heap's no size in the header.)
: file-size ( o -- u ) dup ptr-tag tag-mpz = if cs-sz else drop 0 then ;
: content-kind ( o -- u )
  dup ptr-tag 8 lshift over ptr-other or  8 lshift swap file-size or ;
: content-hash ( o -- h ) dup content rot content-kind murmur64a ;
: content= ( o1 o2 -- flag )
  over content-kind over content-kind <> if 2drop false exit then
  content rot content compare 0= ;
: made@ ( n sh -- o ) sh-objects slab-at @ ;
: made-hash ( n sh -- h ) made@ content-hash ;
: made-same? ( n o sh -- flag ) rot swap made@ content= ;

\ ---- What was met
\ The object with o's content met before, or o itself, which is noted.
: single-of ( o -- o' )
  sharer sh-set htab-ready ?room  dup dup content-hash sharer sh-set htab-find
  if nip sharer made@ exit then
  over sharer sh-objects slab-push ?room
  sharer sh-objects slab-count 1- swap sharer sh-set htab-put ;
: met-before ( o -- r | 0 )
  dup is-exclusive if drop 0 exit then
  0 sharer sh-cache memo-or-0 dup if dup inc then ;
\ The copy c of o, or, c let go, the one like it.
: settled ( o c -- r )
  dup single-of 2dup <> if dup inc swap dec else nip then
  over is-exclusive if nip else tuck swap 0 sharer sh-cache memo! ?room then ;

\ ---- The walk
defer shared ( x -- r )
\ A new constructor or array of o's size, with o's bytes: its fields not counted yet.
: ctor-room ( o -- c )
  {: o :} o ptr-tag o ctor-num-objs  o object-byte-size /ctor - o ctor-num-objs cells -
  alloc-ctor ;
: array-room ( o -- c ) array-size dup alloc-array ;
: twin ( o -- c )
  {: o :} o ptr-tag tag-array = if o array-room else o ctor-room then
  o content drop over cell+ o content nip move ;
: field-shared ( a-addr -- ) dup @ shared swap ! ;
: fields-shared ( c -- ) all-fields cells bounds ?do i field-shared cell +loop ;
: parts-shared ( o -- r )
  dup met-before ?dup if nip exit then
  dup twin  dup ptr-tag tag-array = if 0 over filled then  dup fields-shared settled ;
: leaf-shared ( o -- r ) single-of dup inc ;
: leaf-kind? ( tag -- flag ) tag-mpz tag-string tag-sarray one-of3? ;
:noname ( x -- r )
  dup scalar? if exit then
  dup big? 0= over ptr-tag tag-array = or if parts-shared exit then
  dup ptr-tag leaf-kind? if leaf-shared else dup inc then ; is shared

\ ---- The tables and the list of objects: made at the first call, small again after a
\ large one
: set-made ( -- )
  ['] made-hash ['] made-same? sharer sh-hooks htab-hooks!
  4 sharer sh-hooks sharer sh-set htab-init ?room ;
: objects-empty ( -- )
  sharer sh-objects  dup slab-capacity htab-small-slots > if dup slab-free then
  dup slab-live? if slab-clear else cell swap slab-open ?room then ;
: sharer-empty ( -- )
  sharer sh-set ['] set-made htab-renew  1 1 sharer sh-cache memo-ready ?room
  objects-empty ;
: sharer-free ( -- )
  sharer sh-set htab-free  sharer sh-cache memo-free  sharer sh-objects slab-free ;
' sharer-free context-teardown
lf-rt set-current
: sharecommon-quick ( a -- r ) sharer-empty shared sharer-empty ;
rt-close
base !
