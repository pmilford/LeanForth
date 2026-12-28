\ 64-bit hashing: MurmurHash64A and the 64-bit mixing step, bit for bit as Lean 4.35.0
\ computes them (src/runtime/hash.cpp, MurmurHash2 64-bit by Austin Appleby, public
\ domain; lean.h lean_uint64_mix_hash). A general tool with no Lean knowledge; untrusted.
\ Lean's String.hash is murmur64a of the string's bytes with seed 11, ByteArray.hash the
\ same, mixHash is mix-hash, and Name.hash mixes its parts with it (src/rt/string.fs);
\ any program that must give the same values as Lean, or wants a fast 64-bit hash of
\ bytes, can load this file alone.
\
\ The method. murmur64a: h = seed xor (u * m); each whole block of 8 bytes, read least
\ significant byte first, is multiplied by m, xored with itself shifted right 47,
\ multiplied by m again, xored into h and h multiplied by m; the 1 to 7 bytes left
\ are read the same way into one value, xored into h and h multiplied by m; finally
\ h xor h >> 47, times m, xor h >> 47. m is $c6a4a7935bd1e995; every product is
\ taken modulo 2^64 (the low cell of *). mix-hash ( h k ): k times m, xor k >> 47, xor m
\ (not times: lean.h's text), xored into h, h times m.
\
\ Genericity: any bytes at any address, any seed. A block is read with @ on a host that
\ fetches from any address (x86-64, ARM64: tried while loading), or that is little-endian
\ when the block's address is cell-aligned (always so for Lean's string and byte-array
\ data), else byte by byte; each gives the same value. Needs
\ 64-bit cells: the file refuses to load on another host.
\
\ Cost: linear in u, one multiply-xor round per 8 bytes, no memory, no recursion.
\ Measured on a real run: see docs/development/FORTH_LIBRARY.md, "64-bit hashing".
\
\ State: none (constants made while loading). Requires portability.fs, macro.fs and
\ module.fs.
\ Example: the hash Lean gives "" and "a" as Strings (seed 11), and a mix.
\   s" " 11 murmur64a u.  s" a" 11 murmur64a u.  1723 7 mix-hash u.
\   \ prints: 9877294847684254529 15917291556903334389 17909327291900945388
\ Interface: murmur64a, mix-hash.

base @ decimal
require ./portability.fs
require ./macro.fs
require ./module.fs

1 cells 8 <> [if] .( src/lib/hash64.fs needs 64-bit cells) cr abort [then]

lf-lib-private module-open

\ m in 16-bit pieces: no literal assumes cells wider than 32 bits.
$c6a4 16 lshift $a793 or 32 lshift $5bd1 16 lshift $e995 or or constant murmur-m
47 constant murmur-r
\ Whether a cell holds its least significant byte first.
create endian-probe 1 ,
endian-probe c@ 1 = constant little-endian?

\ The n bytes at addr (0 to 8) as a number, the first least significant.
: le-bytes@ ( addr n -- u ) 0 swap 0 ?do over i + c@ i 3 lshift lshift or loop nip ;
\ Whether @ reads 8 bytes at any address, least significant first (x86-64 and ARM64 do):
\ tried once on the text's odd addresses, a trap or another value says no.
: fetches? ( addr -- flag )
  dup ['] @ catch if 2drop false else swap 8 le-bytes@ = then ;
: any-fetch? ( -- flag ) true s" 0123456789abcdef" drop 8 bounds ?do i fetches? and loop ;
any-fetch? constant unaligned?
\ The 8 bytes at addr, the fast way where it gives the same value (the portable word is
\ always defined, so tests can compare the two).
: aligned? ( addr -- flag ) [ 1 cells 1- ] literal and 0= ;
: le64-portable ( addr -- u )
  dup aligned? little-endian? and if @ else 8 le-bytes@ then ;
unaligned? [if]
macro: le64@ ( addr -- u ) @ ;macro
[else]
: le64@ ( addr -- u ) le64-portable ;
[then]
macro: shift-mix ( k -- k' ) dup murmur-r rshift xor ;macro
macro: mix-block ( k -- k' ) murmur-m * shift-mix murmur-m * ;macro
macro: murmur-block ( h addr -- h' ) le64@ mix-block xor murmur-m * ;macro
: murmur-blocks ( h addr n -- h' ) bounds ?do i murmur-block 8 +loop ;
macro: whole ( addr u -- addr n ) -8 and ;macro
macro: rest ( addr u -- addr' n ) dup -8 and /string ;macro
\ The bytes after the last whole block (1 to 7 of them) as a number: the 8 bytes that end
\ the text shifted down, where the host fetches them and the text has 8.
macro: tail-shifted ( addr u -- x )
  tuck + 8 - @ swap 7 and 8 swap - 3 lshift rshift ;macro
: tail-bytes ( addr u -- x )
  dup 7 > unaligned? and if tail-shifted else rest le-bytes@ then ;
macro: murmur-tail ( h addr u -- h' )
  dup 7 and if tail-bytes xor murmur-m * else 2drop then ;macro
: murmur-body ( h addr u -- h' ) 2dup 2>r whole murmur-blocks 2r> murmur-tail ;

lf-lib set-current
\ MurmurHash64A of the u bytes at addr with seed: hash.cpp's MurmurHash64A.
macro: murmur64a ( addr u seed -- h )
  over murmur-m * xor -rot murmur-body shift-mix murmur-m * shift-mix ;macro
\ lean_uint64_mix_hash: k mixed into h.
macro: mix-hash ( h k -- h' ) murmur-m * shift-mix murmur-m xor xor murmur-m * ;macro

module-close
base !
