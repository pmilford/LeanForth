\ Unit tests of src/lib/hash64.fs: MurmurHash64A and mix-hash against pinned Lean 4.35.0's
\ String.hash (seed 11) and mixHash (values printed by `lean --run`, 2026-12-18), the word
\ read and the byte read giving the same hash at every alignment and tail length, and a
\ load under HEX. tests/rt/lean-values.txt holds 200 more String.hash values.
include ../support/tester.fs
include ../support/checks.fs
hex require ../../src/lib/hash64.fs decimal

\ Lean's values: "", "a", 8 bytes (one block, no tail), 9 bytes, UTF-8 text.
T{ s" " 11 murmur64a s" a" 11 murmur64a -> 9877294847684254529 15917291556903334389 }T
T{ s" abcdefgh" 11 murmur64a s" abcdefghi" 11 murmur64a -> 4343876127666658534 4853633868021991863 }T
T{ s" hello, wörld ∀ 𝔸" 11 murmur64a -> 7332273210039213214 }T
T{ 1723 7 mix-hash -> 17909327291900945388 }T
\ The seed and every byte count: changing either changes the hash.
T{ s" abc" 0 murmur64a s" abc" 11 murmur64a = -> false }T
T{ s" abc" 11 murmur64a s" abd" 11 murmur64a = s" abc" 11 murmur64a s" ab" 11 murmur64a = -> false false }T
T{ 0 0 mix-hash 0 1 mix-hash = 1 0 mix-hash 0 0 mix-hash = -> false false }T
\ A zero length reads nothing, whatever the address.
T{ 0 0 11 murmur64a s" " 11 murmur64a = -> true }T
\ Every offset 0-7 and length 0-24: the same bytes give the same hash at any alignment.
create aligned-copy 40 allot   create shifted 48 allot
: fill-bytes ( addr n -- ) 0 ?do i 37 * 11 + over i + c! loop drop ;
: same? ( off len -- flag )
  aligned-copy over fill-bytes swap shifted + 2dup swap fill-bytes
  over 5 murmur64a swap aligned-copy swap 5 murmur64a = ;
: all-same? ( -- flag )
  true 8 0 do 25 0 do j i same? and loop loop ;
T{ all-same? -> true }T
\ The host's fetch and the portable one agree at every address.
lf-lib-private order+
: same-fetch? ( -- flag ) aligned-copy 40 fill-bytes
  true 32 0 do aligned-copy i + dup le64@ swap le64-portable = and loop ;
T{ same-fetch? aligned-copy fetches? aligned-copy 1+ fetches? any-fetch? unaligned? =
   -> true little-endian? unaligned? true }T
T{ 0 fetches? -> false }T          \ a trap is a no, not a THROW
order-
\ Interfaces: the return stack stays balanced.
T{ s" abc" 11 ' murmur64a rs-checked s" abc" 11 murmur64a = -> true }T
cr .( src/lib/hash64.fs: all tests passed) cr
bye
