\ The SHA-256 of a span of memory: by the system's own, which uses the processor's
\ instructions for it (1.6 GB a second, 2026-12-27), where Linux has its hash socket; else
\ by sha256.fs (65 to 75 MB a second). The value is the same. A general tool with no Lean
\ knowledge. On the trust boundary of a caller that takes the value for the bytes' own:
\ the system is believed, as it is for what it reads from a file.
\
\ Nothing is read a second time from a path: what is hashed are the bytes that the caller
\ holds, and nobody else can change those in between.
\
\ Interface (lf-lib):
\   span-sha256 ( c-addr u digest -- )  the 32 bytes at digest
\   system-sha256 ( c-addr u digest -- flag )  by the system; false: it cannot, or not
\       all of it in one go (2 GB), and what is at digest means nothing
\   system-sha256? ( -- flag )  the system makes such hashes: asked by making one
\   forth-sha256 ( c-addr u digest -- )  by sha256.fs
\   hasher-shut ( -- )  the system's socket closed, if there is one; the next hash opens
\       it again
\ Requires context.fs, process.fs (its system calls), sha256.fs, module.fs.
\
\ Example:
\   create d 32 allot  create t 64 allot
\   s" abc" d span-sha256  d t sha256-hex  t 64 type
\   \ prints: ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
\
\ State: one context record, hsh: the socket bound to the hash's name, opened at the first
\ hash and kept, as the system lets one wait for half a millisecond at each bind
\ (2026-12-28: 21 s for the module files and keys of `import Mathlib`). A message has a
\ descriptor of its own, taken from that socket and closed after it, so no hash can be
\ mixed with another's, also not in a copy of the process, which has the socket too. It
\ is closed by hasher-shut, with its context and with the process, and when a hash did not
\ come, so that no later one rests on it. (forth-sha256 has its record in memory of its
\ own while it runs.)

base @ decimal
require ./portability.fs
require ./bounds.fs     \ cell-take
require ./context.fs
require ./process.fs
require ./sha256.fs
require ./module.fs

lf-lib-private module-open
\ Linux's socket for its hashes (man 7 af_alg; numbers of x86-64): one bound to the name
\ of a hash, and from that a descriptor that takes a message and gives its hash back.
41 constant nr-socket  49 constant nr-bind  43 constant nr-accept
38 constant af-alg
5 1 19 lshift or constant whole-messages   \ SOCK_SEQPACKET, closed in a program started
88 constant alg-bytes   \ struct sockaddr_alg: family, type at 2, two numbers, name at 24
: alg-name ( -- c-addr u ) s" sha256" ;
: address-made ( addr -- )   \ (the family is the low half of its first cell)
  {: at :}  at alg-bytes erase  af-alg at !
  s" hash" at 2 + swap move  alg-name at 24 + swap move ;
: named? ( fd -- flag )
  {: fd | at[ alg-bytes ] :} at[ address-made  fd at[ alg-bytes nr-bind call-3 0= ;
: hasher-open ( -- fd | negative )   \ the socket
  af-alg whole-messages 0 nr-socket call-3 dup 0< if exit then
  dup named? 0= if fd-close -1 then ;
begin-structure /hsh
  field: hsh-kept           \ 1 more than its number, or 0
end-structure
/hsh context-record: hsh
: hasher ( -- fd | negative )
  hsh hsh-kept @ ?dup if 1- exit then
  hasher-open dup 0< 0= if dup 1+ hsh hsh-kept ! then ;
: message-open ( -- fd | negative ) hasher dup 0< 0= if 0 0 nr-accept call-3 then ;
\ One call takes the whole message, or it is not hashed this way.
: message-taken? ( c-addr u fd -- flag ) {: a u fd :} fd a u nr-write again-3 u = ;
: hash-given? ( digest fd -- flag )
  sha-digest-bytes swap fd-read sha-digest-bytes = ;
lf-lib set-current
: hasher-shut ( -- ) hsh hsh-kept cell-take ?dup if 1- fd-close then ;
' hasher-shut context-teardown
lf-lib-private set-current
: message-hashed ( c-addr u digest fd -- flag )
  {: digest fd :}  fd message-taken? dup if drop digest fd hash-given? then  fd fd-close ;
lf-lib set-current
: system-sha256 ( c-addr u digest -- flag )
  message-open dup 0< if 2drop 2drop false else message-hashed then
  dup 0= if hasher-shut then ;
: system-sha256? ( -- flag )
  {: | sum[ sha-digest-bytes ] :}  s" abc" sum[ system-sha256 ;
: forth-sha256 ( c-addr u digest -- )
  {: digest | sha :}  /sha256 allocate throw to sha
  sha sha256-init  sha sha256-update  digest sha sha256-final  sha free throw ;
: span-sha256 ( c-addr u digest -- )
  {: a u digest :}  a u digest system-sha256 0= if a u digest forth-sha256 then ;
module-close
base !
