\ Unit tests of src/lib/span-sha256.fs: known values, the system's hash against sha256.fs's
\ around every padding boundary and over a megabyte, and what happens without the system's.
\ (On a host without the socket the system's word says so, and the same values come.)
include ../support/tester.fs
hex require ../../src/lib/span-sha256.fs base @ decimal constant base-after-load
lf-lib-private order+ lf-lib order+
decimal
T{ base-after-load -> 16 }T
create d1 32 allot  create d2 32 allot  create text 64 allot
: hex$ ( digest -- c-addr u ) text sha256-hex text 64 ;
: spanned ( c-addr u -- c-addr' u' ) d1 span-sha256 d1 hex$ ;
T{ s" " spanned s" e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" compare
   s" abc" spanned s" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" compare -> 0 0 }T

1048576 constant many  many allocate throw constant bytes
: filled ( -- ) many 0 do i 7 * i 8 rshift xor bytes i + c! loop ;  filled
\ Whether this host has the socket: then both ways must agree, else the system's must say no.
s" abc" d1 system-sha256 constant here?
: agree? ( u -- flag )
  d2 32 erase  bytes over d2 forth-sha256  bytes swap d1 system-sha256
  here? if d1 32 d2 32 compare 0= and else 0= then ;
: all-agree? ( n -- flag ) true swap 0 ?do i agree? and loop ;
T{ 200 all-agree?  4095 agree? 4096 agree? 4097 agree? many agree? -> true true true true true }T
\ (The first byte counts, and so does the last.)
: value-of ( u -- c-addr u ) bytes swap spanned save-mem ;
T{ 1000 value-of  bytes c@ 1 xor bytes c! 1000 value-of compare 0=
   1000 value-of  bytes 999 + dup c@ 1 xor swap c! 1000 value-of compare 0= -> false false }T
\ No descriptor is left open: far more hashes than a process may have files.
: many-times ( n -- flag ) true swap 0 ?do s" abc" d1 system-sha256 here? = and loop ;
T{ 3000 many-times -> true }T
: next-fd ( -- fd ) hasher-open dup fd-close ;   \ (the lowest number that is free)
T{ next-fd 10 many-times drop next-fd = -> true }T
\ Without the system's hash the value is the same, by sha256.fs: here the system is asked
\ for one that it does not have.
: no-name ( -- c-addr u ) s" sha999" ;
[defined] replace-word [if]   \ (Gforth 1.0; on 0.7.3 there is no system call either)
  ' no-name ' alg-name replace-word
[then]
d1 32 erase
: refused-often ( n -- flag ) false swap 0 ?do s" abc" d1 system-sha256 or loop ;
here? [if]   \ (next-fd's hasher is refused here, so a pipe's number tells)
  : free-fd ( -- fd ) pipe-open drop fd-close dup fd-close ;
  T{ free-fd 10 refused-often swap free-fd = -> false true }T
[then]
T{ s" abc" d1 system-sha256
   s" abc" spanned s" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" compare
   -> false 0 }T
\ A descriptor that takes nothing, and one that gives nothing back.
T{ s" abc" -1 message-taken?  d1 -1 hash-given? -> false false }T
\ A system that takes, or gives, one byte less than all: no hash of a part is given out.
: one-short ( a1 a2 a3 nr -- r ) drop nip nip 1- ;
[defined] replace-word [if] ' one-short ' again-3 replace-word
  T{ s" abc" 0 message-taken?  d1 0 hash-given? -> false false }T
[then]
\ A system that gives no socket at all.
: refuses ( n1 n2 n3 nr -- -1 ) 2drop 2drop -1 ;
[defined] replace-word [if] ' refuses ' call-3 replace-word [then]
T{ s" abc" d1 system-sha256 -> false }T
here? [if] cr .( tests/lib/span-sha256.fs: the system's hash was compared) [then]
cr .( tests/lib/span-sha256.fs: all tests passed) cr bye
