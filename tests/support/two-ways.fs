\ The words of src/ as machine code, and the way back to Forth: for every comparison of the
\ two. A copy of the process says which it is before it runs anything, so that no
\ comparison can compare one way with itself. Test-only.
\ Before it: nothing translated yet.
\   words-both-ways ( -- n )  translates all of them; how many have machine code
\   as-code ( -- )   this process is to run machine code: ABORTs unless each word that was
\       changed leads to it
\   as-forth ( -- )  this process runs Forth from now on: every word is changed back, and
\       ABORTs unless none leads to machine code. The machine code itself is overwritten:
\       whoever reaches it still gets a THROW (-9)
require ./of-src.fs
require ./leads.fs

lf-native order+
\ The list of changed words is kept, to change them back.
: kept ( -- ) ;
' kept ' given-back replace-word
: src-class ( addr -- class ) of-src? if translated-word else threaded-word then ;
: words-both-ways ( -- n ) ['] src-class words-translated ;
: leading# ( -- n )   \ how many of the words that were changed lead to machine code
  0 changes slab-count 0 ?do i changes slab-at cell+ @ @ code-address? - loop ;
: as-code ( -- )
  changes slab-count dup 0= swap leading# <> or
  abort" two-ways.fs: this process does not run machine code" ;
$F4 constant hlt   \ an instruction that no program may run
: as-forth ( -- )
  as-code  changes slab-count 0 exchanged-from
  leading# abort" two-ways.fs: this process does not run Forth"
  code-base code-used hlt fill ;
previous
