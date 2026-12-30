\ Portable 32-bit hashing (ADR 0016 C4): the same hash values on 32-bit and
\ 64-bit hosts, for open-addressing tables and hash-consing. A general tool
\ with no Lean knowledge; untrusted. A hash value is only a hint for finding
\ a record: it is never an identity, never written to a file and never
\ compared across programs.
\
\ hash-fmix is the 32-bit finaliser of Murmur3 (Austin Appleby, public
\ domain), a bijection on 0 .. 2^32-1 that spreads every input bit over the
\ whole value; every product is masked to 32 bits. hash-step mixes one more
\ 32-bit value into a hash; a record's hash is its fields mixed in turn.
\ hash-bytes is FNV-1a over bytes (Fowler, Noll, Vo; offset basis
\ 2166136261, prime 16777619), read one character at a time.
\
\ fnv64-start and fnv64-step are FNV-1a of 64 bits (basis
\ 14695981039346656037, prime 1099511628211, every product modulo 2^64),
\ one byte a step, for a digest another program computes the same way
\ (front/merged-binders.fs: the export's node codes, scripts/
\ export_simp.lean's codesDigest). They give FNV's values on a host of
\ 64-bit cells alone: fnv64? is false elsewhere, and a caller then has no
\ digest to compare.
\
\ Example: the hash of a record of three 32-bit fields 1 2 3, by hash-3
\ and by hand, below 2^32 on any host; FNV-1a of "a", 0xe40c292c;
\ Murmur3's finaliser of 1; FNV-1a 64 of "a", 0xaf63dc4c8601ec8c (a host
\ of 64-bit cells, fnv64? true).
\   1 2 3 hash-3  dup 1 hash-fmix 2 hash-step 3 hash-step = .
\   u32-mask u> 0= .
\   s" a" hash-bytes .  1 hash-fmix .  fnv64-start char a fnv64-step u.
\   \ prints: -1 -1 3826002220 1364076727 12638187200555641996
\ Interface: hash-fmix, hash-step, hash-3, hash-golden, hash-cell, hash-folded (these
\ three differ with the host's cell), hash-bytes, fnv64?, fnv64-start, fnv64-step.
\ No state. Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./portability.fs
require ./macro.fs
require ./u32.fs
require ./bits.fs
require ./module.fs

lf-lib-private module-open

\ Murmur3's two multipliers, and FNV-1a's basis and prime, built from
\ halves so that no literal needs more than 31 bits.
$85EB 16 lshift $CA6B or constant hash-m1
$C2B2 16 lshift $AE35 or constant hash-m2
$811C 16 lshift $9DC5 or constant fnv-basis
16777619 constant fnv-prime
macro: hash-mul ( h m -- h' ) * u32-mask and ;macro

lf-lib set-current
\ Murmur3's finaliser: h is 0 .. 2^32-1, and so is the result. Each step
\ h xor (h >> n), or h * m masked to 32 bits as hash-mul does, written out
\ in one definition: it runs for every hash (plan 9.4.8z3).
macro: hash-fmix ( h -- h' )
  dup 16 rshift xor hash-m1 * u32-mask and dup 13 rshift xor
  hash-m2 * u32-mask and dup 16 rshift xor ;macro
\ Mix the low 32 bits of x into the hash h.
macro: hash-step ( h x -- h' ) xor u32-mask and hash-fmix ;macro
\ A record of three fields a, b, c: a's finaliser, then b and c mixed in
\ (the hash of terms', levels' and stored names' records).
: hash-3 ( a b c -- h ) rot hash-fmix rot hash-step swap hash-step ;
\ For a table in memory only, keys of whole cells: multiplicative hashing (Knuth), a step
\ a cell with an odd factor near 2^w / 1.618 for cells of w bits, so that keys that differ
\ in any bit spread, high ones too. The product's high bits are the good ones: take those
\ as they are, or hash-folded, for a table that goes by the low bits. A product carries a
\ difference only upwards; folded, its top quarter is mixed into its low bits, so keys
\ that differ from bit 48 of 64 up alone, or from any lower bit, spread over the slots, of
\ a larger table over 2^16 at the least; from bit 52 up over 2^12, and 16 times fewer each
\ 4 bits. (Folded by a half it was 128 slots from bit 36 up and 1 from bit 44 up.)
\ 2^64 / 1.618; on a host of 32-bit cells its low half, odd too.
$9E37 16 lshift $79B9 or 16 lshift 16 lshift
$7F4A 16 lshift $7C15 or or constant hash-golden
macro: hash-cell ( h x -- h' ) + hash-golden * ;macro
cell-bits 3 4 */ constant hash-fold
macro: hash-folded ( h -- h' ) dup hash-fold rshift xor ;macro
\ FNV-1a of the u bytes at addr; 0 bytes give the basis.
: hash-bytes ( addr u -- h )
  fnv-basis -rot over + swap ?do i c@ xor fnv-prime hash-mul loop ;

\ FNV-1a of 64 bits: its prime and basis from 16-bit pieces (no literal
\ of more than 31 bits), built on a host of 64-bit cells alone (a shift
\ past a cell's width is ambiguous, Forth-2012 LSHIFT), 0 elsewhere; a
\ product is a cell's low 64 bits.
cell-bits 64 = constant fnv64?
lf-lib-private set-current
fnv64? [if] 1 40 lshift $1B3 or [else] 0 [then] constant fnv64-prime   \ 1099511628211
fnv64? [if] $CBF2 16 lshift $9CE4 or 32 lshift [else] 0 [then] constant fnv64-high
lf-lib set-current
fnv64? [if] fnv64-high $8422 16 lshift or $2325 or [else] 0 [then] constant fnv64-start
\ The byte c (0 .. 255) mixed into the 64-bit hash h.
: fnv64-step ( h c -- h' ) xor fnv64-prime * ;

module-close
base !   \ the BASE this file was loaded with
