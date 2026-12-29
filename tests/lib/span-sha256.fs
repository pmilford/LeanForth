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
\ The lowest number that is free. (0 where there is no system call, on Gforth 0.7.3.)
: free-fd ( -- fd ) process-copies? if pipe-open drop fd-close dup fd-close else 0 then ;
T{ free-fd 10 many-times drop free-fd = -> true }T

\ ---- The socket is kept: one for all hashes, until it is closed, by the caller or with
\ its context.
: kept ( -- n ) hsh hsh-kept @ ;
: kept? ( -- flag ) kept 0<> ;
: abc-hashed ( -- ) s" abc" d1 span-sha256 ;
: abc? ( -- flag )
  s" abc" spanned s" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" compare 0= ;
T{ abc? kept abc? swap kept = kept? here? = -> true true true true }T
T{ hasher-shut kept? hasher-shut kept? abc? kept? here? = -> false false true true }T
hasher-shut free-fd constant lowest
T{ abc-hashed free-fd lowest <> here? =  hasher-shut free-fd lowest = -> true true }T
context-new throw constant other
: hashed-there ( -- kept? ) other context-use abc-hashed kept? context-main context-use ;
T{ hashed-there here? = kept?  other context-free free-fd lowest = -> true false 0 true }T

\ ---- A copy of the process has the socket too. Both use it at once, and each has its own
\ hashes.
: nth-hashed? ( k -- flag )
  4000 mod bytes over d1 span-sha256  bytes swap d2 forth-sha256  d1 32 d2 32 compare 0= ;
: hashes? ( n from -- flag ) true swap rot bounds ?do i nth-hashed? and loop ;
: copy-hashes ( -- ) 400 1 hashes? if 0 else 1 then process-end ;
process-copies? [if]
  : both-hash ( -- here? there )
    abc-hashed process-fork dup 0= if copy-hashes then
    400 2001 hashes? swap process-ended status-code drop ;
  T{ both-hash -> true 0 }T
[then]

\ ---- Without the system's hash the value is the same, by sha256.fs: here the system is
\ asked for one that it does not have. No descriptor is lost by it.
: no-name ( -- c-addr u ) s" sha999" ;
: alg-named ( -- c-addr u ) s" sha256" ;   \ the right one again
hasher-shut
[defined] replace-word [if]   \ (Gforth 1.0; on 0.7.3 there is no system call either)
  ' no-name ' alg-name replace-word
[then]
d1 32 erase
: refused-often ( n -- flag ) false swap 0 ?do s" abc" d1 system-sha256 or loop ;
here? [if] T{ 10 refused-often kept? free-fd lowest = -> false false true }T [then]
T{ s" abc" d1 system-sha256
   s" abc" spanned s" ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" compare
   -> false 0 }T
\ A descriptor that takes nothing, and one that gives nothing back.
T{ s" abc" -1 message-taken?  d1 -1 hash-given? -> false false }T
\ A system that takes, or gives, one byte less than all: no hash of a part is given out.
: one-short ( a1 a2 a3 nr -- r ) drop nip nip 1- ;
[defined] replace-word [if]
  ' alg-named ' alg-name replace-word  abc-hashed
  ' one-short ' again-3 replace-word
  T{ s" abc" 0 message-taken?  d1 0 hash-given? -> false false }T
  \ A hash that did not come: the socket is not kept, and the value is right.
  T{ kept? here? = abc? kept? -> true true false }T
[then]
\ A system that gives no socket at all.
: refuses ( n1 n2 n3 nr -- -1 ) 2drop 2drop -1 ;
[defined] replace-word [if] ' refuses ' call-3 replace-word [then]
T{ s" abc" d1 system-sha256 -> false }T
here? [if] cr .( tests/lib/span-sha256.fs: the system's hash was compared) [then]
cr .( tests/lib/span-sha256.fs: all tests passed) cr bye
