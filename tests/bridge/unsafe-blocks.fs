\ Unit tests of imported unsafe inductive types and imported mutual groups of unsafe or
\ partial definitions (ADR 0023, Amendment 1, I10 and I11): a file's unsafe declaration has
\ them checked in Lean's relaxed mode, a block whole and a group whole; a safe one never
\ sees them; and a block or a group that is not what Lean writes is the import's fault.
include ../support/heap-watch.fs
include support.fs
include env-double.fs

lf-bridge-private order+
wordlist dup order+ set-current   \ the test's own names first
include base-double.fs

\ ---- What an add says, and the class of a constant's slot after it.
: refusal ( -- a-addr ) refusals 1- refusal@ ;
: refused-as? ( r c-addr u code -- flag )   \ of the add just made
  >r rot obj-tag 0<>  refusal refusal-code @ r> <> or if 2drop false exit then
  refusal refusal-text @ string-text 2swap search nip nip ;
: slot-of ( n -- d | -1 )
  lf-env-view drop  -1 swap lf-input-count 0 ?do
    i lf-input-name lean-name dup 2 pick name-eq if rot drop i -rot then dec loop drop ;
: class ( n -- class | -1 ) slot-of dup 0< 0= if lf-env-relaxed then ;
: accepted? ( n -- flag ) slot-of dup 0< if drop false else lf-env-accepted nip ok? then ;

\ ---- The imports: A, and the unsafe block S : Prop | mk : (S -> A) -> S, made by the add.
: S ( -- e ) s" S" cst ;
: S.mk ( -- n ) s" S" nm s" mk" nm. ;
: S.rec ( -- n ) s" S" nm s" rec" nm. ;
: S-decl ( -- decl )
  S.mk S A all S all ctor-decl none list-cons
  >r s" S" nm prop r> type-decl none list-cons >r none 0 r> 1 block-of ;
none quotient ax-A ci with constant over-A
over-A ref S-decl add took constant blocked            \ newest first: S.rec, S.mk, S
ks-close
: using ( env type value safety -- r )   \ def x : TYPE := VALUE, added
  {: e t v f :} e ref s" x" t v f def add ;
\ def x : (S -> A) -> S := S.mk, and def x : Prop := S.
: S-uses ( env safety -- r )
  >r S A all S all S.mk none expr-mk-const r> using ;
: S-names ( env safety -- r ) >r prop S r> using ;

\ ---- An unsafe definition has the block checked whole: its slots relaxed, none accepted.
T{ blocked 0 S-uses obj-tag ks-relaxed? -> 1 true }T
T{ s" S" nm class S.mk class S.rec class -> lf-safety-unsafe dup dup }T
T{ s" S" nm accepted? S.mk accepted? S.rec accepted? s" A" nm accepted? -> false false false true }T
ks-close
\ The file's own unsafe block may use it (as in Lean/Util/FoldConsts); a safe one may not.
: V-over-S ( unsafe -- r )   \ inductive V : Prop | mk : S -> V
  >r  blocked ref  s" V" nm s" mk" nm. S s" V" cst all ctor-decl none list-cons
  >r s" V" nm prop r> type-decl none list-cons >r none 0 r> r> block-of add ;
T{ 1 V-over-S obj-tag ks-relaxed?  s" V" nm class  0 V-over-S obj-tag
   -> 1 true lf-safety-unsafe 0 }T
ks-close
T{ blocked 0 S-uses obj-tag ks-relaxed? -> 1 true }T
ks-close
\ A safe declaration, in Lean's words, before anything is asked and after the block is there.
: uses-S ( -- c-addr u ) s" it uses unsafe declaration 'S'" ;
T{ blocked 1 S-names uses-S exit-rejected refused-as? -> true }T
T{ blocked 0 S-names obj-tag  blocked 1 S-names uses-S exit-rejected refused-as? -> 1 true }T
\ The kernel alone, the bridge's own refusals out of the way.
: alone ( decl -- outcome code )
  blocked ks-enter drop  mk-empty-array swap ci array-push 100000 ks-run ks-code ks-leave ;
T{ s" n1" prop S 1 def alone  s" n2" S A all S all S.mk none expr-mk-const thm alone
   -> outcome-rejected lf-diag-uses-unsafe outcome-rejected lf-diag-uses-unsafe }T
\ A safe import over the block, whoever asks for it.
: withheld ( -- c-addr u ) s" the constant 'S' is unsafe or partial, and a safe constant uses it" ;
blocked ref s" su" prop S 1 def ci with constant over-block
T{ over-block prop s" su" cst 0 using withheld exit-malformed refused-as? -> true }T
ks-close

\ ---- Lies about the block. The byte of one member of a copy of the block set to safe:
\ a block is all of one class.
: member@ ( k -- cinfo ) blocked swap 0 ?do tl loop hd ;
: byte-of ( val kind -- a-addr )   \ the byte that says unsafe
  over ctor-num-objs cells swap case info-induct of 1 endof info-rec of 1 endof 0 swap endcase
  + 8 + + ;
: unsafe-byte ( k -- a-addr ) member@ dup cinfo-val swap cinfo-kind byte-of ;
: made-safe ( k xt -- )   \ xt runs while member k says that it is safe
  >r unsafe-byte  0 over c!  r> swap >r execute  1 r> c! ;
T{ 0 unsafe-byte c@ 1 unsafe-byte c@ 2 unsafe-byte c@ -> 1 1 1 }T
: mixed ( -- c-addr u ) s" is not of the kind or safety its block needs" ;
: mixed? ( -- flag ) blocked 0 S-names mixed exit-malformed refused-as? ;
T{ ' mixed? 0 swap made-safe  ks-close  ' mixed? 1 swap made-safe  ks-close -> true true }T
\ With the type itself safe, a safe use is asked for as such, and finds an unsafe constructor.
: safe-type? ( -- flag ) blocked 1 S-names mixed exit-malformed refused-as? ;
T{ ' safe-type? 2 swap made-safe  ks-close -> true }T
\ All three safe: the kernel checks a safe block, and positivity refuses it.
: all-safe? ( -- flag )
  blocked 1 S-names s" LeanForth's kernel rejected" exit-rejected refused-as? ;
: two-safe? ( -- flag ) 1 ['] all-safe? made-safe ;
: three-safe? ( -- flag ) 0 ['] two-safe? made-safe ;
T{ ' three-safe? 2 swap made-safe  ks-close -> true }T
\ A block without its recursor: the kernel refuses what Lean cannot have written.
over-A ref 2 member@ ref with 1 member@ ref with constant no-rec
T{ no-rec 0 S-names obj-tag 0= refusal refusal-code @ exit-malformed = -> true true }T
ks-close

\ ---- Mutual groups. ping and pong, each by the other; p and q, partial.
: listing ( decl names -- decl )   \ of a definition: its `all` list another
  over decl-val 3 rot ctor-set ;
: ping-pong ( -- names ) s" ping" nm s" pong" nm list2 ;
: ping ( -- cinfo ) s" ping" A s" pong" cst 0 def ping-pong listing ci ;
: pong ( -- cinfo ) s" pong" A s" ping" cst 0 def ping-pong listing ci ;
: p-q ( -- names ) s" p" nm s" q" nm list2 ;
over-A ref ping with pong with
  s" p" A s" q" cst 2 def p-q listing ci with  s" q" A s" p" cst 2 def p-q listing ci with
constant grouped-imports
: by-name ( env c-addr u -- r ) cst A swap 0 using ;
T{ grouped-imports s" ping" by-name obj-tag ks-relaxed?  s" ping" nm class s" pong" nm class
   -> 1 true lf-safety-unsafe lf-safety-unsafe }T
T{ s" ping" nm slot-of s" pong" nm slot-of - -> -1 }T         \ in the list's order
T{ s" ping" nm accepted? s" pong" nm accepted? -> false false }T
lf-input-count constant slots
T{ grouped-imports s" pong" by-name obj-tag lf-input-count slots - -> 1 1 }T   \ once a session
T{ grouped-imports s" p" by-name obj-tag s" p" nm class s" q" nm class
   -> 1 lf-safety-partial lf-safety-partial }T
T{ grouped-imports A s" ping" cst 1 using s" it uses unsafe declaration 'ping'" exit-rejected
   refused-as?
   grouped-imports A s" p" cst 1 using s" must not contain partial declaration 'p'" exit-rejected
   refused-as? -> true true }T
ks-close
\ What only a member's value uses is checked before the group: the axiom a0 : A.
: by-a0 ( -- decl ) s" ping" A s" a0" cst 0 def ping-pong listing ;
over-A ref s" a0" A 0 ax ci with by-a0 ci with pong with constant over-a0
T{ over-a0 s" pong" by-name obj-tag ks-relaxed? s" a0" nm accepted? -> 1 true true }T
ks-close
\ A group whose second member is wrong: the whole group is refused, whoever is asked for.
over-A ref ping with s" pong" A A 0 def ping-pong listing ci with constant wrong-group
: rejected-group? ( c-addr u -- flag )
  wrong-group -rot by-name s" LeanForth's kernel rejected" exit-rejected refused-as? ;
T{ s" ping" rejected-group?  s" pong" rejected-group?  s" ping" nm class s" ping" nm accepted?
   -> true true 0 false }T
ks-close

\ ---- Lies about the group: the list is the file's word.
: lie? ( env c-addr u -- flag )   \ of the import ping; ends the session
  2>r s" ping" by-name 2r> exit-malformed refused-as? ks-close ;
: no-group ( -- c-addr u ) s" is not a definition of the mutual group that names it" ;
: ping-and ( cinfo -- env ) over-A ref ping with swap with ;
T{ over-A ref ping with s" unknown constant 'pong'" lie? -> true }T                 \ no such one
T{ s" pong" A s" ping" cst 0 def ci ping-and no-group lie? -> true }T               \ its list: itself
T{ s" pong" A s" ping" cst 2 def ping-pong listing ci ping-and no-group lie? -> true }T  \ partial
T{ s" pong" A s" a" cst 1 def ping-pong listing ci ping-and no-group lie? -> true }T     \ safe
T{ s" pong" A s" a" cst 0 opq ci ping-and no-group lie? -> true }T                  \ an opaque
T{ s" pong" A 0 ax ci ping-and no-group lie? -> true }T                             \ an axiom
: pong-ping ( -- names ) s" pong" nm s" ping" nm list2 ;
T{ s" pong" A s" ping" cst 0 def pong-ping listing ci ping-and no-group lie? -> true }T
T{ over-A ref s" ping" A s" ping" cst 0 def 3 box listing ci with
   s" malformed list of names" lie? -> true }T
\ A name twice: the kernel's rule for a group.
: twice ( -- names ) s" ping" nm s" ping" nm list2 ;
over-A ref s" ping" A s" ping" cst 0 def twice listing ci with constant twice-imports
T{ twice-imports s" ping" by-name s" LeanForth's kernel rejected" exit-rejected refused-as?
   s" ping" nm accepted? -> true false }T
." unsafe-blocks: done" cr bye
