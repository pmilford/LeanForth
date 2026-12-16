\ Lean's identifier characters (Lean 4.35.0, Init/Meta/Defs.lean: isIdFirst,
\ isIdRest, isLetterLike, isSubScriptAlnum), shared by the name speller
\ (present/name-text.fs) and the Lean-source lexer (syntax/lexer.fs), so
\ the two read identifiers by one rule. Untrusted; LeanForth-specific
\ (Lean's rules). No state: the tables are laid while loading.
\
\ lean-char ( c-addr u -- code n ) the first character of a non-empty text:
\ its code point and length in bytes, or its first byte and 0 when the text
\ does not start with a valid UTF-8 sequence.
\ lean-id-first? ( code -- flag ) Lean's isIdFirst: ASCII letters, _ and
\ isLetterLike (Greek but λ, Π and Σ, Coptic, Greek Extended, the
\ letterlike block, Latin-1 letters but × and ÷, Latin Extended-A,
\ mathematical Latin).
\ lean-id-rest? ( code -- flag ) Lean's isIdRest: isIdFirst, digits, ' ! ?
\ and isSubScriptAlnum: subscript digits ₀-₉, letters ₐ-ₜ and ᵢ-ᵪ, and ⱼ
\ (not the subscript signs ₊ ₋ ₌ ₍ ₎).
\
\ Example:
\   s" λx" lean-char . lean-id-first? .   \ 2 0: λ is a token, not a letter
\   s" α₁" lean-char drop lean-id-first? .   \ -1
\ Loads in decimal whatever BASE is, then restores it.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/bytes.fs

: lean-char ( c-addr u -- code n )
  over swap utf8-length ?dup if tuck utf8-decode swap else c@ 0 then ;
\ Ranges ( lo , hi , ) of code points.
create lean-id-first-ranges
  $41 , $5a ,  $5f , $5f ,  $61 , $7a ,  $c0 , $d6 ,  $d8 , $f6 ,  $f8 , $17f ,
  $391 , $39f ,  $3a1 , $3a2 ,  $3a4 , $3a9 ,  $3b1 , $3ba ,  $3bc , $3fb ,
  $1f00 , $1ffe ,  $2100 , $214f ,  $1d49c , $1d59f ,
here lean-id-first-ranges - 2 cells / constant lean-id-first#
create lean-id-rest-ranges
  $21 , $21 ,  $27 , $27 ,  $30 , $39 ,  $3f , $3f ,
  $2080 , $2089 ,  $2090 , $209c ,  $1d62 , $1d6a ,  $2c7c , $2c7c ,
here lean-id-rest-ranges - 2 cells / constant lean-id-rest#
: lean-id-first? ( code -- flag ) lean-id-first-ranges lean-id-first# in-ranges? ;
: lean-id-rest? ( code -- flag )
  dup lean-id-first? if drop true else lean-id-rest-ranges lean-id-rest# in-ranges? then ;

base !   \ the BASE this file was loaded with
