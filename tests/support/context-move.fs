\ Test support: moving the main context, as a declaration that grows it
\ may (lib/context.fs: "Never keep a member's address across a context
\ switch or a declaration"), but on every run and whatever the host's
\ RESIZE does.
\   context-moved ( -- ) the main context copied to a new block and made
\     current, the old block overwritten with $5A and freed, so that
\     anything still read through an old address is seen to be wrong.
\   self-addresses ( -- n ) the current context's cells that hold an
\     address inside that context, without those that name a store or a
\     slab of the input (the marks' owners, core/input.fs: they are only
\     compared, so after a move the marks hold no more and the input is
\     not intact).
\ Include after the modules under test (a later one may move the context
\ itself). Test-only.
require ../../src/lib/context.fs
require ../../src/core/input.fs
lf-lib-private order+   \ context-main! is private to lib/context.fs
: context-copy ( -- context ) context-bytes allocate throw
  lf-context @ over context-bytes move ;
: context-moved ( -- )
  lf-context @ context-copy context-main! dup context-bytes $5a fill free throw ;
order-
: context-inside? ( x -- flag ) lf-context @ dup context-bytes + within ;
: input-owner? ( x -- flag )
  false lf-input-stores# 0 ?do over i lf-input-store = or loop
  lf-input-slabs# 0 ?do over i lf-input-slab = or loop nip ;
: self-address? ( x -- flag ) dup context-inside? if input-owner? 0= else drop false then ;
: self-addresses ( -- n )
  0 lf-context @ context-bytes bounds ?do i @ self-address? - 1 cells +loop ;
