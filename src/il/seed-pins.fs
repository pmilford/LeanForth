\ The seeds that LeanForth is made for (docs/adr/0039-pinned-seeds.md): the names of the
\ three files with Lean's code, of the index beside them, and the SHA-256 of each. Lean's
\ code reads a Lean file and says what its theorems are, so other seeds can make the
\ kernel check another statement than the one that is written; so each run compares.
\
\ Whoever makes seeds of another Lean or changes scripts/dump_ir.lean changes these lines
\ in the same commit: scripts/make-seeds.sh prints the new ones (docs/development/SEED.md,
\ "A new Lean version"). The same Lean gives the same bytes on every machine.
\
\ Words (lf-il):
\   seeds# ( -- 3 ), seed-texts ( -- texts )  the names, each after a slash, in the order
\       in which the seeds are loaded, and as number seeds# that of the index
\   seed-pinned? ( digest k -- flag )  is that the SHA-256 of seed k (from 0)?
\   seed-pin ( k -- digest ), index-pinned ( -- digest )  the known ones; the index's is
\       that of its header, which has those of all its parts (seed-index.fs)
\ Example: is a file init.seed the known one?
\   create d sha-digest-bytes allot
\   s" init.seed" slurp-file d span-sha256  d 0 seed-pinned? .
\ State: none; the hashes are written once, while this file loads.

base @ decimal
require ../lib/module.fs
require ../lib/fields.fs
require ../lib/sha256.fs
require ../lib/texts.fs
require ./il.fs

lf-il-private module-open
: digest, ( c-addr u -- )   \ from its 64 hexadecimal digits
  sha-digest-bytes 2* <> throw
  here sha-digest-bytes allot sha-digest-bytes hex>bytes 0= throw ;
align here
s" 588f46300671c38ac2bf3d5309008a9118c8d4410cd21fa07778871d00671ffd" digest,   \ init.seed
s" 0d25b7bd32570c77e69809b959a6bcca2e1db0b12fcb1693a71d984735526e7b" digest,   \ std.seed
s" f5aa85aaafeb776c9e8c31dba2cb09d8bbd86823c532daf0b8e157df7dd10e12" digest,   \ lean.seed
s" 04a191f5bef66cff9c9985c3ed06b0e8fb7994c8871fd3f87c0ee0a13946b54d" digest,   \ the index
constant pins
lf-il set-current
3 constant seeds#
texts-begin texts+ /init.seed /std.seed /lean.seed /seeds.index
texts-end constant seed-texts
: seed-pin ( k -- digest ) sha-digest-bytes * pins + ;
: index-pinned ( -- digest ) seeds# seed-pin ;
: seed-pinned? ( digest k -- flag ) seed-pin same-digest? ;
module-close
base !
