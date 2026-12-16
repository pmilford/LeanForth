\ Tests of src/lib/prefix-table.fs, outside the checker: the header's
\ example, the longest token a text starts with (as long as the text, as
\ long as the longest token, none), numbers kept from the first add, the
\ empty token refused, the tokens as interned names, growth past the hash
\ table's first size, every heap request refused in turn (full, the table
\ unchanged), and the blocks freed. Run from the repository root.
include ../support/tester.fs
include ../support/heap-watch.fs
require ../../src/lib/prefix-table.fs

\ The header's example.
T{ prefix-new nip -> outcome-ok }T
prefix-new drop constant tokens
T{ s" <" 1 tokens prefix-add s" <=" 2 tokens prefix-add -> outcome-ok outcome-ok }T
T{ s" <= x" tokens prefix-longest s" <x" tokens prefix-longest s" x" tokens prefix-longest
   -> 2 2 1 1 0 0 }T
\ The text as long as a token, shorter than the longest, and empty.
T{ s" <=" tokens prefix-longest s" " tokens prefix-longest -> 2 2 0 0 }T
\ A token added again keeps its first number; the empty one is refused.
T{ s" <" 9 tokens prefix-add s" <" tokens prefix-find -> outcome-ok 1 true }T
T{ s" " 3 tokens prefix-add s" >" tokens prefix-find -> outcome-invalid false }T
T{ tokens prefix-count 0 tokens prefix-text s" <" compare 1 tokens prefix-text s" <=" compare
   -> 2 0 0 }T
tokens prefix-free

\ Many tokens: the table grows; each is found by its bytes, a longer one
\ first, and named by its number.
prefix-new drop constant many
: name# ( n -- c-addr u ) 0 <# #s [char] t hold #> ;
: fill-many ( n -- outcome )
  0 ?do i name# i many prefix-add dup ok? 0= if unloop exit then drop loop outcome-ok ;
T{ 300 fill-many many prefix-count -> outcome-ok 300 }T
T{ s" t299x" many prefix-longest s" t29" many prefix-longest s" t2" many prefix-longest
   -> 4 299 3 29 2 2 }T
T{ 123 many prefix-text s" t123" compare -> 0 }T
many prefix-free

\ Every heap request refused in turn: prefix-new and twelve adds end ok or
\ full, a full add leaves the table as it was, and nothing stays allocated.
variable fulls  variable bads
: adds ( t -- outcome )
  12 0 ?do i name# i 3 pick prefix-add dup ok? 0= if nip unloop exit then drop loop drop outcome-ok ;
: kept? ( t -- flag ) dup prefix-count 0 ?do i name# 2 pick prefix-find 0= if drop unloop false exit then
  i <> if drop unloop false exit then loop drop true ;
: sweep-run ( k -- )
  live-blocks @ >r heap-refusals ! prefix-new dup ok? 0= if 2drop 1 fulls +! else drop
    dup adds dup outcome-full = if drop 1 fulls +! dup kept? 0= if 1 bads +! then
    else ok? 0= if 1 bads +! then then prefix-free then
  live-blocks @ r> <> if 1 bads +! then ;
: sweep ( -- fulls bads )
  0 fulls ! 0 bads ! 1 begin dup sweep-run 1+ heap-refusals @ until drop 0 heap-refusals !
  fulls @ bads @ ;
T{ sweep 0= swap 0> -> true true }T

bye
