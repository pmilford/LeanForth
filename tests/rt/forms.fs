\ Unit tests of the runtime's forms, the replaceable boundary (src/rt/words.fs, "Forms";
\ review M5): two entries switched to other definitions before the runtime loads, one to
\ Gforth code where Gforth has its AMD64 assembler, and one entry's inline form to a call;
\ the switches reach the runtime's own callers and inline uses, and the replay of pinned
\ Lean's values (tests/rt/lean-values.fs) runs with them. Also the template generator's
\ refusal of a text too long (rt-gen-long).
include ../support/tester.fs
require ../../src/rt/words.fs
lf-rt order+

\ is-exclusive as another definition that counts its calls (lean.h's count of 1).
variable alt-calls
: alt-is-exclusive ( o -- u8 ) 1 alt-calls +! @ $ffffffff and 1 = 1 and ;
' alt-is-exclusive rt-form-code is-exclusive
\ uint64-add as an AMD64 code word (the stack pointer in di, the new one returned in ax),
\ else as another definition.
[defined] abi-code [defined] machine and [if] machine s" amd64" compare 0= [else] false [then]
[if]
abi-code code-uint64-add ( a b -- c )
  8 di d) ax lea  di ) dx mov  dx ax ) add  ret
end-code
[else]
: code-uint64-add ( a b -- c ) + ;
[then]
' code-uint64-add rt-form-code uint64-add
\ nat-add's inline form becomes a call of its reference.
rt-form-reference nat-add
require ../../src/load/rt.fs

: refused ( i*x xt -- code ) catch >r depth 0 ?do drop loop r> ;
: named? ( addr u entry -- addr u entry flag ) >r 2dup r@ macro-name compare 0= r> swap ;
: entry-named ( addr u -- entry|0 )
  rt-macros begin dup while named? if nip nip exit then macro-next repeat nip nip ;
: form-named ( "name" -- form ) parse-name entry-named macro-form ;
\ Each entry has the form it was switched to; the others are inline.
T{ form-named uint64-add form-named is-exclusive form-named nat-add form-named nat-sub
   -> form-code form-code form-reference form-inline }T
\ lf-rt's uint64-add is the code word.
T{ s" uint64-add" lf-rt search-wordlist drop ' code-uint64-add = 2 3 uint64-add -> true 5 }T
\ Inline uses compile a call of the replacement, or of nat-add's reference: shorter code
\ than nat-sub's inline body.
: inl-u64 ( a b -- c ) [ lf-rt-inline order+ ] uint64-add [ order- ] ;
T{ -1 2 inl-u64 1 63 lshift dup inl-u64 -> 1 0 }T
: inl-excl ( o -- u8 ) [ lf-rt-inline order+ ] is-exclusive [ order- ] ;
T{ alt-calls @ 0 0 0 alloc-ctor dup inl-excl swap dec alt-calls @ rot - -> 1 1 }T
here :noname [ lf-rt-inline order+ ] nat-add [ order- ] ; drop here swap - constant call-size
here :noname [ lf-rt-inline order+ ] nat-sub [ order- ] ; drop here swap - constant body-size
T{ call-size body-size < 3 box 4 box nat-add -> true 7 box }T
\ The runtime's own callers call the replacement: array-push asks is-exclusive.
T{ alt-calls @ mk-empty-array 1 box array-push dec alt-calls @ swap - 0> -> true }T
\ A switch after its entry exists is refused.
T{ ' noop s" rt-form-code nat-sub" ' evaluate refused -> rt-form-late }T
T{ s" rt-form-reference box" ' evaluate refused -> rt-form-late }T
\ The generator refuses an expanded template longer than its 512 characters.
create long-name 300 allot  long-name 300 char x fill
T{ long-name 300 s" y" gen-names s" ~ ~" ' gen refused -> rt-gen-long }T
T{ s" ab" s" cd" gen-names s" 1 constant ~^" gen abcd -> 1 }T
\ rt-macro: refuses a definition without a stack comment, a comment never closed and a body without
\ its ;macro (each an abort, -2); a \ in the body skips the rest of its line.
T{ s" rt-macro: zz-bad1 1 + ;macro" ' evaluate refused -> -2 }T
T{ s" rt-macro: zz-bad2 ( a -- b" ' evaluate refused -> -2 }T
T{ s" rt-macro: zz-bad3 ( a -- b ) 1 +" ' evaluate refused -> -2 }T
rt-macro: zz-twice ( x -- y )  \ a comment inside the body, skipped: dup 7 + ;macro
  dup + ;macro
T{ 4 zz-twice -> 8 }T
cr .( src/rt/words.fs: the forms switch every caller) cr
\ The replay of pinned Lean's 2767 values with the two replacements in place (it ends the run).
include lean-values.fs
