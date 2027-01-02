\ Unit tests of bridge/units.fs and units-check.fs: the second check of a file's declarations
\ in another process than the one that ran the file's code. The first part is recheck.fs's
\ tests whole, with that second check: the text written after pass 1, everything of pass 1
\ let go, the text read, and the check over it. Then what only this way has: a text that is
\ cut, longer or of another form is no text; and each lie of the other process, with its
\ true twin beside it.
include ../support/scratch.fs  own-scratch
: by-hand-over ( -- ) ;   \ recheck-cases.fs then checks through handed-way.fs
include recheck-cases.fs
require ../../src/bridge/paired.fs

\ ---- What this way does otherwise. A module that cannot be read refuses the whole file (a
\ plain check refuses the declarations that need an import).
left-out  missing on
T{ ends recheck-why string-text s" no such module" search nip nip  s" fine" verdict
   -> outcome-invalid true -1 }T

\ ---- When the imports of the finished file are asked for others than their modules' (a
\ file with the header): another map of them than the first kernel call saw, or a constant
\ of the file's under an import's name. Else none can differ.
: touched-in? ( env kenv -- flag )
  rv rv-kenv ! rv rv-env !  imports-touched?  0 rv rv-kenv !  0 rv rv-env ! ;
: touched? ( kenv -- flag ) dup as-env swap touched-in? ;
: with-own ( cinfo -- kenv ) env @ own-of list-cons env @ 0 environment ;
seen-d ref indirect  view file!
T{ kenv' touched?  seen-d ref with-own touched?  s" own" type0 0 ax ci with-own touched? -> false true false }T
\ (Where nothing says that an import is another, the exported part of d is still asked: with
\ the map of the first kernel call no line v is written, though d's two parts differ.)
s" d" prop s" hidA" cst 1 def ci indirect  view file!
T{ ends s" t" verdict s" t" s" the exported and the private part of 'd' (module P) differ" why?
   out$ s\" \nv " search nip nip -> outcome-ok 4 true false }T
\ Another map of the modules' numbers, in the private or in the public view.
: numbers-anew ( kenv -- kenv ) dup 2 9 box ctor-set ;
: seen-by ( private public -- env ) 0 ctor-2 1 ctor-1 ;
T{ kenv' dup kenv' seen-by swap touched-in?  kenv' dup numbers-anew kenv' seen-by swap touched-in?
   kenv' dup kenv' numbers-anew seen-by swap touched-in? -> false true true }T
T{ imports-anew kenv' touched?  0 file! kenv' touched? -> true true }T
\ What the map of the numbers says of d is asked about, not believed: that it is no import, or
\ one of a module that has no d (P is module 0, None 1), or of no module at all. A constant that
\ is the same as the real one is no reason to pass it: `elab FILE` does not.
: other-numbers ( -- )   \ t rests on d by way of hidT, and the finished file has another map
  seen-d ref indirect  s" None" nm 0 md-part 0 md-part module+  0 file! ;
: d-other ( -- c-addr u ) s" it uses 'd', which was another constant when it was elaborated" ;
: d-lacks ( -- c-addr u ) s" the exported and the private part of 'd' (module P) differ" ;
other-numbers                                        T{ ends s" t" verdict -> outcome-ok 0 }T
other-numbers  s" d" nm homes-without                T{ ends s" t" verdict s" t" d-other why? -> outcome-ok 2 true }T
other-numbers  1 s" d" home-is                       T{ ends s" t" verdict s" t" d-lacks why? -> outcome-ok 4 true }T
other-numbers  99 s" d" home-is                      T{ ends s" t" verdict s" t" d-other why? -> outcome-ok 2 true }T
\ An equal theorem of an import without a number is the same one, as for `elab FILE`.
real-hidT as-hidT  mp-closure  kenv' rv rv-kenv !  index-filled
\ (A Nat too large for a scalar is an object, whose address the bound alone would refuse too.)
: big-nat ( -- nat ) 1 62 lshift 1- box dup nat-mul ;
T{ 0 box module-number  1 box module-number  big-nat dup scalar? swap module-number -> 0 -1 false -1 }T
T{ s" hidT" nm real-hidT homeless-state  s" hidT" nm seen-hidT homeless-state
   s" nowhere" nm real-hidT homeless-state -> 0 state-changed state-changed }T
recheck-free

\ ---- A text that is not whole is none: every cut of one, more after its end, and lines of
\ another form.
: fine-world ( -- ) real-hidT as-hidT  s" t" by-hidT adds  fine adds ;
: written ( -- ) kenv' dup handed drop  recheck-free refusals-free ;
: text? ( c-addr u -- flag ) copied units-read ;
: cuts-read ( -- n ) 0 out$ nip 0 ?do out$ drop i text? if 1+ then loop ;
/slab context-record: made   \ a text of the test's own
: made{ ( -- ) made slab-free 1 1 28 lshift made slab-init throw ;
: +t ( c-addr u -- ) made slab-append throw ;
: +l ( c-addr u -- ) +t s\" \n" +t ;
: made? ( -- flag ) made slab-data text? ;
: after-end ( c-addr u -- flag ) made{ out$ +t +l made? ;
\ A text of these lines before the last, f.
: lines? ( c-addr u -- flag ) made{ s" s 0 A" +l s" u 0 1 0" +l s" l x" +l +l s" f 1" +l made? ;
fine-world written
T{ out$ text? handed# handed-finished? handed-stop -> true 2 true 0 0 }T
T{ cuts-read -> 0 }T
\ The last line says whether the file has the imports of its text: 1 or 0, nothing else.
: last-line? ( c-addr u -- flag ) made{ +l made? ;
T{ s" f 1" last-line? handed-text-imports?  s" f 0" last-line? handed-text-imports? -> true true true false }T
T{ s" f" last-line?  s" f 2" last-line?  s" f 1 1" last-line? -> false false false }T
T{ s" f 1" after-end  s" s 0 A" after-end  s" " after-end -> false false false }T
: A-name ( -- name ) s" A" nm ;
T{ s" o 0 0 0" lines?  s" u 1 0 2 0" lines? -> true true }T
T{ s" u 0 1 0 1" lines?  s" u 0 1 0 2" lines?  s" u 0 1 3" lines?  s" u 2 1 0" lines? -> false false false false }T
T{ s" u 0 1" lines?  s" i 1 0" lines?  s" i 2 0 5" lines?  s" i 1 0 -5" lines? -> false false false false }T
T{ s" i 1 0 5 6" lines?  s" z" lines?  s" zz 1" lines?  s" s 0 A B" lines? -> false false false false }T
T{ s" s 0 A%" lines?  s" s  A" lines?  s" s 9 A" lines?  s" n 0 x" lines? -> false false false false }T
T{ s" r 0 1 text 1" lines?  s" r 6 1 text 1" lines?  s" r 256 1 text 1" lines?  s" r 1 1 text 1 1" lines?
   -> false false false true }T
T{ refusals 0 refusal@ refusal-text @ string-text s" text" compare -> 1 0 }T
T{ s" a 0 1" lines? handed-unowned array-size  s" a" lines?  s" a 1" lines? -> true 1 false false }T
T{ s" a 1 1" lines? handed-unowned 0 array-uget-borrowed handed-beside? -> true true }T
T{ s" a 0 1" lines? handed-unowned 0 array-uget-borrowed handed-beside? -> true false }T
T{ s" p 1 1" lines? handed-misshown 0 array-uget-borrowed tl unbox  s" p 2 1" lines?  s" p 1" lines?
   -> true 1 false false }T
T{ s" c 3" lines? handed-own#  s" u 0 1 0" lines? handed-own#  s" c" lines? -> true 3 true -1 false }T
T{ s" v 1 1" lines? A-name handed-replaced  s" v 5 1" lines? A-name handed-replaced
   s" c 3" lines? A-name handed-replaced -> true 1 true 5 true 0 }T
\ Then no proof of an earlier run is used for the file (ADR 0029).
T{ s" v 1 1" lines? rows-unfit s" its code changed constants without the kernel" compare
   s" c 3" lines? rows-unfit nip -> true 0 true 0 }T
T{ s" v 0 1" lines?  s" v 6 1" lines?  s" v 1" lines?  s" v 1 2" lines?  s" v 1 1 1" lines?  s" v x 1" lines?
   -> false false false false false false }T
T{ made{ s" l x" +l s" f 1" +l made? -> false }T                \ a line of no unit
\ What a layer above says of names: any number of texts, the empty one too.
: texts-of ( k -- n )   \ how many the k-th name has
  handed-texts swap array-uget-borrowed tl array-size ;
: text-of ( k i -- c-addr u ) swap handed-texts swap array-uget-borrowed tl swap array-uget-borrowed string-text ;
T{ s\" y 1 a%20b % c\ny 0" lines?  handed-texts array-size  0 texts-of  1 texts-of
   0 0 text-of s" a b" compare  0 1 text-of nip  handed-texts 0 array-uget-borrowed hd A-name name-eq 0<>
   -> true 2 3 0 0 0 true }T
T{ s" y" lines?  s" y 2 a" lines?  s" y 1 a%" lines?  s" y 1 a  b" lines? -> false false false false }T
\ A file opened: a line of its name, its mark and its sum; what is no such line reaches no list either.
T{ s" w a/b.txt 7 -" lines?  s" w" lines?  s" w a" lines?  s" w a b" lines?  s" w a 7" lines?  s" w a 7 8 9" lines?
   -> true false false false false false }T
variable files  2variable last-file
: file-seen ( c-addr u mark sum-addr sum-u -- ) 2drop drop save-mem last-file 2!  1 files +! ;
: files-of ( c-addr u -- n ) files off  copied ['] file-seen units-files  files @ ;
T{ s\" w a% 7 -\nw\nw a\nw a b\nw a b -\nW x 7 -\nl w\n" files-of  s\" u 0 1 0\nw one 1 -\nw two%20words 2 -" files-of
   last-file 2@ s" two words" compare  s" " files-of -> 0 2 0 0 }T
\ (What lies under the names is the caller's: here how many bytes they have.)
: sizes+ ( n c-addr u mark sum-addr sum-u -- n' ) nip nip + nip + ;
T{ 7 s\" w a 1 -\nw two%20words 2 xy" ' sizes+ units-files -> 20 }T
\ The mark is another one when the file was written, or another came to its name, and 0 for none.
s" marked" scratch-file 2constant marked
: written-now ( c-addr u -- )   \ those bytes, some ticks of the system's clock after the last
  30 [ also forth ] ms [ previous ]  marked w/o create-file throw >r r@ write-file throw r> close-file throw ;
: mark-now ( -- mark ) marked file-mark ;
T{ mark-now -> 0 }T   s" one" written-now
\ (Gforth 0.7.3 lets Forth ask the system nothing: each mark is 0 there, and nothing is built.)
create asked /stat allot   marked asked true name-stat errno-no-call <> constant marks?
marks? [if]
T{ mark-now 0=  mark-now mark-now = -> false true }T
T{ mark-now s" two" written-now mark-now =  mark-now s" three" written-now mark-now = -> false false }T
\ Other bytes, as many, and the old time of the writing set again: the last change tells.
: with-marked ( c-addr u -- )   \ a shell line, $f that file
  s" f='" marked s+ s" '; " s+ 2swap s+ [ also forth ] system [ previous ] ;
: written-at ( -- sec nsec ) marked asked true name-stat throw  asked stat-modified ;
T{ mark-now written-at  s\" cp -p \"$f\" \"$f.t\"" with-marked  s" eerht" written-now
   s\" touch -r \"$f.t\" \"$f\"; rm \"$f.t\"" with-marked  written-at d=  swap mark-now = -> true false }T
[then]
variable sum#
: mark-told ( name-addr name-u mark sum-addr sum-u -- ) sum# ! drop files ! 2drop ;
: told ( -- ) fine-world written  out$ copied ['] mark-told units-files ;
marks? [if]
T{ marked file-opened  mark-now  s" four" written-now  told  files @ =  files @ mark-now =  sum# @ -> true false 1 }T
[else]  marked file-opened  [then]
\ With its sum, or what else the caller says of it, asked once for a name.
\ A name noted with what xt says of it.
: file-noted-as ( xt name-addr name-u as-addr as-u -- )
  file-noted? if rot execute noted-ended else drop then ;
: file-noted ( name-addr name-u xt -- ) -rot 2dup file-noted-as ;
variable asks   : said-of ( name-addr name-u -- c-addr u ) 2drop 1 asks +!  s" abc" ;
s" marked.2" scratch-file 2constant marked2
T{ marked2 ' said-of file-noted  marked2 ' said-of file-noted  told  files @ sum# @ asks @ -> 0 3 1 }T
\ Under another name: that one is told, and the mark and the sum are of the file itself.
marks? [if]
T{ s" six" written-now  ' said-of marked s" @/m" file-noted-as  told  files @ mark-now =  sum# @ -> true 3 }T
[else]  ' said-of marked s" @/m" file-noted-as  [then]
T{ files-opened$ s" @/m" search nip nip  ' said-of marked2 s" @/m" file-noted-as  asks @ -> true asks @ }T
marked delete-file throw
\ Those that this process opened are handed over once each, in their order, with the end or
\ the reason of a stop, whatever was read or let go before.
T{ s" x/one" file-opened s" x one" file-opened s" x/one" file-opened  fine-world written  out$ files-of
   last-file 2@ s" x one" compare  units-let-go  out$ text?  handed-texts array-size -> 5 0 true 0 }T
: one-text ( -- a )   \ A with two texts, one of them empty
  mk-empty-array A-name counted  mk-empty-array s" 1 = 1" mk-string array-push s" " mk-string array-push
  0 ctor-2 array-push ;
T{ one-text texts-told  fine-world written  out$ text?  handed# 0>  0 texts-of  0 0 text-of s" 1 = 1" compare
   0 1 text-of nip  handed-texts 0 array-uget-borrowed hd A-name name-eq 0<> -> true true 2 0 0 true }T
mk-empty-array texts-told
\ How many functions ran as Forth, handed over with the end of a file and with a stop.
T{ s" m 7" lines? handed-bodies  s" m" lines?  s" m x" lines?  s" m 1000001" lines?  s" m 1 1" lines?
   -> true 7 false false false false }T
variable as-forth  :noname ( -- n ) as-forth @ ; is bodies-now
T{ 3 as-forth !  fine-world written  out$ text? handed-bodies
   0 as-forth !  fine-world written  out$ text? handed-bodies -> true 3 true 0 }T
T{ made{ made?  s" e" +l made? handed-finished? -> false true false }T
\ A run that stopped, with the refusals so far.
\ A text that says Lean reported errors: one line of its own, wherever it is.
T{ s\" u 0 1 0\ne\n" units-failed?  s" e" units-failed?  s\" f 1\n" units-failed?  s\" w e\nee\n" units-failed?
   s" " units-failed? -> true true false false false }T
: stopped-text ( -- ) out-new  s" it stopped" mk-string 3 true out units-stopped ;
T{ stopped-text out$ files-of -> 5 }T
T{ 4 as-forth !  stopped-text  0 as-forth !  out$ text? handed-bodies -> true 4 }T
refusals-free  s" w" A A thm env @ swap add drop  stopped-text  refusals-free
T{ out$ text? handed-stop swap string-text s" it stopped" compare handed-told? handed-finished? refusals
   -> true 3 0 true false 1 }T
T{ made{ s" x 1 0 all%20well" +l made?  made{ s" x 1 8 why" +l made? -> false false }T
refusals-free

\ ---- The lies: texts made here for the world of real-hidT, about t : A := hidT and others.
\ The names 1 to 6 are P, A, hidT, t, u and hidA; an address is an object's.
: checked-made ( -- outcome )
  recheck-free refusals-free  made slab-data text? 0= abort" no text"
  ['] world-parts true units-check ;
: lie{ ( -- )
  fine-world written  made{ s" s 0 P" +l s" s 0 A" +l s" s 0 hidT" +l s" s 0 t" +l s" s 0 u" +l
  s" s 0 hidA" +l ;
: }lie ( -- outcome ) s" f 1" +l checked-made ;
: address+ ( x -- ) s"  " +t u>decimal +l ;
: in-main ( c-addr u -- cinfo ) nm env @ swap scan-env ;
: in-private ( k -- cinfo )
  regions' @ 2 array-uget-borrowed 1 ctor-get md-constants swap array-uget-borrowed ;
: meant-A ( -- ) s" i 2 1" +t s" A" in-main address+ ;
: meant-hidT ( -- ) s" i 3 1" +t s" hidT" in-main address+ ;
: meta ( -- )
  s\" l {\"meta\":{\"exporter\":{\"name\":\"x\",\"version\":\"1\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"none\",\"version\":\"4.35.0\"}}}" +l ;
: name-in ( c-addr u -- ) s\" ,\"str\":{\"pre\":0,\"str\":\"" +t +t s\" \"}}" +l ;
: in-line ( n -- ) s\" l {\"in\":" +t u>decimal +t ;
: const-line ( n e -- )
  s\" l {\"const\":{\"name\":" +t swap u>decimal +t s\" ,\"us\":[]},\"ie\":" +t u>decimal +t s" }" +l ;
: thm-line ( n v -- )   \ theorem number n : A := expression v
  s\" l {\"thm\":{\"all\":[" +t over u>decimal +t s\" ],\"levelParams\":[],\"name\":" +t
  swap u>decimal +t s\" ,\"type\":0,\"value\":" +t u>decimal +t s" }}" +l ;
\ The lines of a theorem of that name, of type A, whose proof is the other name's constant.
: proof-lines ( name-a name-u value-a value-u -- )
  meta  1 in-line 2swap name-in  2 in-line s" A" name-in  2 0 const-line
  3 in-line name-in  3 1 const-line  1 1 thm-line ;
: t-unit ( -- ) s" u 0 1 0" +l  s" t" s" hidT" proof-lines ;
: t? ( -- outcome code ) }lie s" t" verdict ;
: other-text ( -- c-addr u ) s" which was another constant when it was elaborated" ;
: foreign-text ( -- c-addr u ) s" which was not this file's import when it was elaborated" ;
\ The truth, and a real constant's own address.
lie{ meant-A meant-hidT t-unit                       T{ t? s" t" axioms# -> outcome-ok 0 2 }T
lie{ meant-A s" i 3 1" +t 2 in-private address+ t-unit   T{ t? s" t" axioms# -> outcome-ok 0 2 }T
\ Another constant's address, none's, none of that module's; no word of the name at all.
lie{ meant-A s" i 3 1" +t s" A" in-main address+ t-unit
T{ t? s" t" foreign-text why? -> outcome-ok 2 true }T
lie{ meant-A s" i 3 1 8" +l t-unit                   T{ t? -> outcome-ok 2 }T
lie{ meant-A s" i 3 1 9223372036854775807" +l t-unit    T{ t? -> outcome-ok 2 }T
lie{ meant-A s" i 3 4" +t s" hidT" in-main address+ t-unit   T{ t? -> outcome-ok 2 }T
lie{ meant-A s" i 3 0" +t s" hidT" in-main address+ t-unit   T{ t? -> outcome-ok 2 }T
lie{ meant-A t-unit                                  T{ t? s" t" other-text why? -> outcome-ok 2 true }T
lie{ meant-A s" i 3 0 1" +l t-unit                  T{ t? s" t" other-text why? -> outcome-ok 2 true }T
lie{ meant-A s" i 3 0 3" +l t-unit                  T{ t? s" t" foreign-text why? -> outcome-ok 2 true }T
lie{ meant-A s" i 3 0 2" +l t-unit
T{ t? s" t" s" which Lean code put into the environment without the kernel" why? -> outcome-ok 2 true }T
\ Two modules with one theorem: Lean keeps the object of the later, Q, and can name the
\ earlier, P, as its module. So an address is looked for in the module said, in the one
\ whose object is kept, then in the others that the file imports.
: hidT-in-Q ( -- )
  fine-world  s" Q" nm seen-hidT 1 md-part real-hidT 1 md-part module+  written
  made{ s" s 0 P" +l s" s 0 A" +l s" s 0 hidT" +l s" s 0 t" +l s" s 0 Q" +l meant-A ;
: hidT-at ( module# region -- )   \ that region's last constant of the name, said to be of a module
  swap s" i 3 " +t u>decimal +t  regions' @ swap array-uget-borrowed 1 ctor-get
  s" hidT" nm swap shown-in address+  t-unit ;
hidT-in-Q 1 2 hidT-at                                T{ t? -> outcome-ok 0 }T
hidT-in-Q 5 5 hidT-at                                T{ t? -> outcome-ok 0 }T
hidT-in-Q 1 5 hidT-at                                T{ t? -> outcome-ok 0 }T
hidT-in-Q 5 2 hidT-at                                T{ t? -> outcome-ok 0 }T
hidT-in-Q 4 2 hidT-at                                T{ t? -> outcome-ok 2 }T
\ An import that the other process says the finished file has otherwise is no constant: what
\ rests on it is refused, in the words of a plain check, whatever is said of its address.
: replaced-as ( state -- )   \ hidT, named by t with its own address
  meant-A meant-hidT t-unit  s" v " +t u>decimal +t s"  3" +l ;
: exported-differs ( -- c-addr u ) s" the exported and the private part of 'hidT' (module P) differ" ;
lie{ state-changed replaced-as                       T{ t? s" t" other-text why? -> outcome-ok 2 true }T
lie{ state-dropped replaced-as
T{ t? s" t" s" 'hidT', which is not in the finished file" why? -> outcome-ok 2 true }T
lie{ state-foreign replaced-as
T{ t? s" t" s" 'hidT', which is not what its module holds" why? -> outcome-ok 2 true }T
lie{ state-apart replaced-as                         T{ t? s" t" exported-differs why? -> outcome-ok 4 true }T
lie{ meant-A s" i 3 1 8" +l t-unit s" v 5 3" +l         T{ t? s" t" exported-differs why? -> outcome-ok 4 true }T
\ (An import that the file had replaced when it named it, and one that a unit does not reach.)
lie{ meant-A s" i 3 0 3" +l t-unit s" v 5 3" +l         T{ t? s" t" foreign-text why? -> outcome-ok 2 true }T
lie{ meant-A meant-hidT t-unit s" v 5 5" +l           T{ t? -> outcome-ok 0 }T
\ (Or a constant of no module: the module is told as the anonymous name.)
lie{ meant-A s" s 0 nowhere" +l s" u 0 1 0" +l s" t" s" nowhere" proof-lines s" v 5 7" +l
T{ t? s" t" s" the exported and the private part of 'nowhere' (module [anonymous]) differ" why? -> outcome-ok 4 true }T
\ An own constant that was refused, not named among the uses, or said to be an import.
: false-u ( -- ) s" u 0 1 0" +l  s" u" s" A" proof-lines ;
: t-by-u ( c-addr u -- ) +l  s" t" s" u" proof-lines ;
lie{ meant-A false-u s" u 0 1 0 0" t-by-u
T{ t? s" u" verdict s" t" s" it uses 'u', which was refused" why? -> outcome-ok 1 1 true }T
lie{ meant-A false-u s" u 0 1 0" t-by-u              T{ t? -> outcome-ok 2 }T
lie{ meant-A s" i 5 1" +t s" hidT" in-main address+ false-u s" u 0 1 0" t-by-u   T{ t? -> outcome-ok 2 }T
\ A name that a module has, hidden from the file, for a constant of the file's.
lie{ meant-A meant-hidT s" u 0 1 0" +l s" hidA" s" hidT" proof-lines
T{ }lie s" hidA" verdict s" hidA" s" two constants named 'hidA', in this file and in P" why?
   -> outcome-ok 2 true }T
\ A safe declaration over an import's unsafe constant, which the other process should never
\ hand over: the kernel alone says no, also when it is said to be a mutual declaration.
: bad-lie{ ( -- )
  0 bad-def bad-seen written  made{ s" s 0 P" +l s" s 0 A" +l s" s 0 bad" +l s" s 0 t" +l
  meant-A s" i 3 1" +t s" bad" in-main address+ ;
: t-by-bad ( -- outcome code flag )
  s" t" s" bad" proof-lines  t? s" t" s" refused it over the real constants" why? ;
bad-lie{ s" u 0 1 0" +l  T{ t-by-bad ks-code -> outcome-ok 1 true lf-diag-uses-unsafe }T
bad-lie{ s" u 1 1 0" +l  T{ t-by-bad ks-code -> outcome-ok 1 true lf-diag-uses-unsafe }T
\ The quotient's constants (ADR 0037 Q9): a unit each, over the file's own Eq. The lines are
\ those of constants made here, whatever the first pass had.
: l-line ( c-addr u -- outcome ) s" l " +t +l outcome-ok ;
: unit-of ( cinfos c-addr u -- )   \ of these, with that line of the unit
  +l  false ['] l-line ks-lines-to abort" not written" ;
: one-of ( cinfo -- cinfos ) mk-empty-array swap array-push ;
: quot-one-of ( k -- cinfos ) quot-infos swap array-uget-borrowed dup inc one-of ;
: Eq-unit ( -- )
  mk-empty-array eq-ind array-push eq-refl array-push eq-rec array-push  s" u 0 1 0" unit-of ;
: Quot-unit ( -- ) 0 quot-one-of  s" u 0 1 0 0" unit-of ;
: mk-unit ( -- ) 1 quot-one-of  s" u 0 1 0 0 1" unit-of ;
: lift-unit ( cinfos -- ) s" u 0 1 0 0 1 2" unit-of ;
: ind-unit ( -- ) 3 quot-one-of  s" u 0 1 0 0 1 2 3" unit-of ;
lie{ Eq-unit Quot-unit mk-unit 2 quot-one-of lift-unit ind-unit
T{ }lie quot-codes -> outcome-ok 0 0 0 0 }T
\ One whose type is not Lean's: the kernel only warns, and the check refuses it.
: false-lift ( -- cinfos ) quot-lift cinfo-val dup val-name counted swap val-params counted type0
  cval-new 2 quotv-new info-quot cinfo-new one-of ;
lie{ Eq-unit Quot-unit mk-unit false-lift lift-unit ind-unit
T{ }lie quot-codes -> outcome-ok 0 0 1 0 }T
\ One left out, one before the constant that it rests on, all without the file's Eq.
lie{ Eq-unit Quot-unit 2 quot-one-of s" u 0 1 0 0 1" unit-of 3 quot-one-of s" u 0 1 0 0 1 2" unit-of
T{ }lie quot-codes -> outcome-ok 0 -1 0 2 }T
lie{ Eq-unit 1 quot-one-of s" u 0 1 0 0" unit-of 0 quot-one-of s" u 0 1 0 0" unit-of
T{ }lie quot-codes 2drop -> outcome-ok 0 2 }T
lie{ 0 quot-one-of s" u 0 1 0" unit-of               T{ }lie quot-codes 2drop drop 0= -> outcome-ok false }T
\ `Quot` alone over an Eq of the imports (no process of ours hands that over): Eq, which its
\ terms do not name, is one of the names that it uses, so it is checked first.
: imported-Eq ( -- )
  none eq-ind with eq-refl with eq-rec with hidD over-Plain  fine adds  written
  made{ s" s 0 P" +l s" s 0 Eq" +l  s" i 2 1" +t s" Eq" in-main address+ ;
imported-Eq 0 quot-one-of s" u 0 1 0" unit-of
T{ }lie s" Quot" verdict -> outcome-ok 0 }T
\ An axiom said to be one of the four: its name is held once Quot is there.
lie{ Eq-unit Quot-unit s" Quot" nm s" mk" nm. none prop cval 0 axiom-val 0 cinfo-new one-of
s" u 0 1 0 0 1" unit-of  2 quot-one-of lift-unit     T{ }lie quot-codes -> outcome-ok 0 1 0 -1 }T
\ One twice.
lie{ Eq-unit Quot-unit Quot-unit
T{ }lie recheck-why string-text s" has two declarations of one name, 'Quot'" search nip nip
   -> outcome-invalid true }T
\ Two constants of the finished file with one name.
lie{ meant-A meant-hidT t-unit t-unit
T{ }lie recheck-why string-text s" has two declarations of one name, 't'" search nip nip s" t" verdict
   -> outcome-invalid true -1 }T
\ One that is not final said to be the finished file's: none there, an equal one, another one.
: old-t ( value-a value-u -- ) 2>r s" u 0 0 0" +l  s" t" 2r> proof-lines ;
: first-state ( -- outcome state )   \ how the first unit's constants stand
  }lie 0 handed@ handed-state @ ;
lie{ meant-A meant-hidT s" hidT" old-t               T{ first-state -> outcome-ok state-dropped }T
lie{ meant-A meant-hidT s" hidT" old-t t-unit        T{ first-state -> outcome-ok state-same }T
lie{ meant-A meant-hidT s" A" old-t t-unit           T{ first-state -> outcome-ok state-changed }T
lie{ meant-A meant-hidT s" u 0 1 2" +l s" t" s" hidT" proof-lines
T{ first-state -> outcome-ok state-changed }T
\ What the file's process says that the public part of its module misshows: a unit's
\ constant is, and what rests on it; a name of no final unit is a stray, one that Lean code
\ put into the file is none.
: strays# ( -- n ) 0 [: ( n name -- n' ) stray-lacking? if 10 else 1 then + ;] strays-each ;
: under? ( c-addr u -- flag ) nm slot-of misshown-under 0< 0= ;
: settled-text ( -- t? strays ) }lie abort" not checked"  lf-env-view drop units-settle
  s" t" under? strays# ;
lie{ meant-A meant-hidT t-unit                       T{ settled-text -> false 0 }T
lie{ meant-A meant-hidT t-unit s" p 0 4" +l          T{ settled-text -> true 0 }T
lie{ meant-A meant-hidT t-unit s" p 0 5" +l s" p 1 3" +l   T{ settled-text -> false 11 }T
lie{ meant-A meant-hidT t-unit s" a 0 5" +l s" p 0 5" +l   T{ settled-text -> false 0 }T
\ An import that such a constant hides is changed; one beside which the file has its own is not.
: hidT-changed? ( -- flag )
  }lie abort" not checked"  lf-env-view drop units-settle  s" t" nm slot-of changed-under 0< 0= ;
lie{ meant-A meant-hidT t-unit s" a 0 3" +l          T{ hidT-changed? -> true }T
lie{ meant-A meant-hidT t-unit s" a 1 3" +l          T{ hidT-changed? -> false }T
\ ---- The finished file's constants beside those of Lean's module (units-compare.fs).
: ways ( -- n1 .. n6 same? ) cmp-renumbered 0 do i false compared drop loop compared-same? ;
: beside ( c1 .. cn n -- n1 .. n6 same? ) md-part no-imports swap units-compare 0= abort" not compared" ways ;
: hidT-proof ( c-addr u -- cinfo ) A s" hidT" cst thm ci ;
: truth ( -- ) lie{ meant-A meant-hidT t-unit }lie abort" not checked" ;
: def-t ( type value hints -- cinfo ) >r 2>r s" t" 2r> r> def ci ;
truth
T{ s" t" hidT-proof 1 beside                         -> 1 0 0 0 0 0 true }T
T{ s" t" A s" u" cst thm ci 1 beside                 -> 0 0 1 0 0 0 false }T
T{ s" t" prop s" hidT" cst thm ci 1 beside           -> 0 0 0 1 0 0 false }T
T{ A s" hidT" cst 1 def-t 1 beside                   -> 0 0 0 1 0 0 false }T
T{ s" w" hidT-proof 1 beside                         -> 0 0 0 0 1 1 false }T
T{ s" w" hidT-proof s" t" hidT-proof 2 beside        -> 1 0 0 0 0 1 false }T
T{ s" t" s" x" fv s" hidT" cst thm ci 1 beside       -> 0 0 0 1 0 0 false }T   \ no lines of it
T{ no-imports 0 box units-compare                               -> false }T
\ Lean's module, whose outer parts (what an importer reads) must show the same.
: outer-t ( type -- md ) >r s" t" r> 0 ax ci 1 md-part ;
: with-outer ( type -- flag )
  cl-again  >r s" t" hidT-proof 1 md-part  r@ outer-t r> outer-t 2 pick outers!  no-imports P rot units-agree ;
T{ A with-outer  prop with-outer
   cl-reason string-text s" the exported and the private part of 't' (module P) differ" search nip nip
   -> true false true }T
cl-again
T{ no-imports P s" /nonexistent" msg-new units-compare-with   -> false }T
cl-again
\ A name that Lean code put into the file; a unit that the finished file has otherwise.
lie{ meant-A meant-hidT t-unit s" a 0 5" +l
T{ }lie s" t" hidT-proof 1 beside                    -> outcome-ok 1 0 0 0 1 0 false }T
T{ s" t" hidT-proof s" u" hidT-proof 2 beside        -> 1 0 0 1 0 0 false }T
lie{ meant-A meant-hidT s" u 0 1 1" +l s" t" s" hidT" proof-lines
T{ }lie s" t" hidT-proof 1 beside                    -> outcome-ok 0 0 0 1 0 0 false }T
\ One that is not final is none of the file's.
lie{ meant-A meant-hidT s" hidT" old-t
T{ }lie s" t" hidT-proof 1 beside                    -> outcome-ok 0 0 0 0 0 1 false }T
\ The program of a command, a constant whose name holds the command's number: one but for
\ the number (paired.fs), in lines as in objects (tests/bridge/paired.fs).
: part-line ( n pre c-addr u -- )   \ name n: the text behind name pre
  2swap swap in-line s\" ,\"str\":{\"pre\":" +t u>decimal +t s\" ,\"str\":\"" +t +t s\" \"}}" +l ;
: number-line ( n pre i -- )
  -rot swap in-line s\" ,\"num\":{\"i\":" +t swap u>decimal +t s\" ,\"pre\":" +t u>decimal +t s" }}" +l ;
: name-lines ( N -- )   \ initFn._@.M.N._hygCtx._hyg.2 is name 10
  >r 4 0 s" initFn" part-line  5 4 s" _@" part-line  6 5 s" M" part-line  7 6 r> number-line
  8 7 s" _hygCtx" part-line  9 8 s" _hyg" part-line  10 9 2 number-line ;
\ theorem ... : A := value
: program-lines ( N value-a value-u -- )
  meta  2 in-line s" A" name-in  2 0 const-line  3 in-line name-in  3 1 const-line
  name-lines  10 1 thm-line ;
: program-unit ( N value-a value-u -- ) s" u 0 1 0" +l program-lines ;
: told-names ( N -- )   \ the same name, 13 in the text's own table
  s" s 0 initFn" +l s" s 7 _@" +l s" s 8 M" +l s" n 9 " +t u>decimal +l
  s" s 10 _hygCtx" +l s" s 11 _hyg" +l s" n 12 2" +l ;
: init-text ( N value-a value-u -- outcome )
  lie{ meant-A meant-hidT 2 pick told-names s" b" +l s" t 0 5 13" +l program-unit }lie ;
: program ( N -- name )
  s" initFn" nm s" _@" nm. s" M" nm. swap nm# s" _hygCtx" nm. s" _hyg" nm. 2 nm# ;
\ Lean's module: that program : A := value, which fills u; and the file's answer beside it.
: program-of ( value N -- cinfo ) program own {: v n all :}  n none A cval v all thm-val 2 decl ci ;
: filled-by ( name name -- a )   \ initialize NAME1 with NAME2
  0 ctor-2 1 exprs  s" Lean.regularInitAttr" dotted swap 0 ctor-2 1 exprs ;
: init-import ( -- imports ) s" Init" nm import-of 1 exprs ;
: fills-by ( value N -- md )
  dup >r program-of 1 exprs {: cs :}
  init-import cs names-of cs mk-empty-array s" u" nm r> program filled-by 0 5 1 alloc-ctor
  4 field! 3 field! 2 field! 1 field! 0 field! ;
: fills-u ( N c-addr u -- md ) cst swap fills-by ;
: beside-renamed ( md -- renamed different here lean )
  init-import swap units-compare 0= abort" not compared"  handed-inits compare-renamed
  cmp-renamed compared# cmp-different compared# cmp-here compared# cmp-lean compared# ;
T{ 5 s" hidT" init-text  9 s" hidT" fills-u beside-renamed  compared-alike? -> outcome-ok 1 0 0 0 true }T
T{ 9 s" hidT" fills-u beside-renamed -> 1 0 0 0 }T
T{ 9 s" A" fills-u beside-renamed  compared-alike? -> 0 0 1 1 false }T
\ Lines that were not read beside Lean's have no place, and nobody looks there for a partner.
: changed-init ( N value-a value-u -- outcome )
  lie{ meant-A meant-hidT 2 pick told-names s" b" +l s" t 0 5 13" +l  s" u 0 1 1" +l program-lines }lie ;
T{ 5 s" hidT" changed-init  9 s" hidT" fills-u beside-renamed -> outcome-ok 0 0 1 1 }T
\ One of Lean's that cannot be written as lines (a free variable in it) is no partner.
T{ 5 s" hidT" init-text  s" x" fv 9 fills-by beside-renamed  compared-alike? -> outcome-ok 0 0 1 1 false }T
\ A place is unit and declaration in one number, and 0 for a declaration that has no room there.
T{ 0 5 line-place placed-at  3 0 line-place placed-at  7 1 line-bits lshift 1- line-place placed-at 1+ line-bits rshift -> 0 5 3 0 7 1 }T
T{ 0 1 line-bits lshift line-place  3 -1 line-place -> 0 0 }T
\ What `initialize` leaves goes over as it is: each entry of its attribute, in order; and
\ that nothing was said is another thing than that there is nothing.
: entry-of ( name c-addr u -- entry ) nm swap 0 ctor-2 ;   \ the text is filled by the name
: two-lists ( -- entries )
  s" a" nm s" b" entry-of 5 program s" c" entry-of 2 exprs
  s" d" nm s" e" entry-of 1 exprs  2 exprs ;
: name-type. ( name -- ) s" " msg-new swap msg-name+ string-text type space ;
: entry-type ( entry -- ) pair-parts swap name-type. name-type. ;
: list-type ( a -- ) ['] entry-type array-each ." / " ;
: handed-types ( -- ) handed-inits ?dup if ['] list-type array-each else ." none" then ;
[defined] >string-execute [if]   \ (printed-text aborts on a host without it)
: went-over ( entries|0 -- c-addr u )
  inits-told  fine-world written  out$ text? 0= abort" no text"
  ['] handed-types printed-text ;
T{ two-lists went-over s" b a c initFn._@.M.5._hygCtx._hyg.2 / e d / " compare -> 0 }T
T{ mk-empty-array mk-empty-array 2 exprs went-over s" / / " compare -> 0 }T
T{ 0 went-over s" none" compare -> 0 }T
[else] .( bridge/units: left out, as this Forth cannot keep what a word prints: the 3 tests of went-over, what `initialize` leaves) cr [then]
\ A line of them that is none: before it is said that they come; that said twice; of a third
\ attribute; with a name less or more.
T{ s" t 0 1 1" lines?  s\" b\nt 0 1 1" lines?  s\" b\nb" lines?
   s\" b\nt 2 1 1" lines?  s\" b\nt 0 1" lines?  s\" b\nt 0 1 1 1" lines?
   -> false true false false false false }T
\ A line whose end is wrong has counted up none of its names: they would stay for ever.
: name-count ( c-addr u -- n )   \ of the first name, after a text that is none
  lines? abort" a text"  un un-list @ 0 array-uget-borrowed rc@ ;
T{ s\" b\nb" name-count  s\" b\nt 0 1 1 1" name-count = -> true }T
\ A unit of other lines than one declaration's; one that cannot be read; a wrong proof.
lie{ meant-A meant-hidT t-unit s" t" s" hidT" proof-lines   T{ }lie -> outcome-invalid }T
lie{ meant-A meant-hidT s" u 0 1 0" +l meta          T{ }lie -> outcome-invalid }T
lie{ meant-A meant-hidT t-unit s" l {" +l
T{ }lie recheck-why string-text s" handed over cannot be read" search nip nip -> outcome-invalid true }T
lie{ meant-A meant-hidT s" u 0 1 0" +l s" t" s" A" proof-lines   T{ t? -> outcome-ok 1 }T
\ (Such a unit is no other's equal, nor a theorem of Lean's.)
: lean-t ( -- cinfo ) s" t" A s" hidT" cst thm ci ;
lie{ meant-A meant-hidT t-unit t-unit s" l {" +l
T{ }lie 0 1 equal-units? 1 0 equal-units? 0 0 equal-units? -> outcome-invalid false false true }T
lean-t constant of-unit-1   of-unit-1 1 swap 0 rv rv-homes memo! drop
T{ of-unit-1 lean-t theorem-beside? -> false }T
\ (Said to be a mutual declaration of one: the kernel checks the same line.)
lie{ meant-A meant-hidT s" u 1 1 0" +l s" t" s" hidT" proof-lines   T{ t? -> outcome-ok 0 }T
: and-u ( -- ) s" t" s" hidT" proof-lines  4 in-line s" u" name-in  4 1 thm-line ;
lie{ meant-A meant-hidT s" u 0 1 0" +l and-u
T{ t? s" u" verdict -> outcome-ok 4 -1 }T
\ A number in a declaration needs Nat, when the other process said what Nat was: a file that
\ has none may have a number.
: names-of-n ( -- outcome u )   \ n : A := 5; how many names it is said to use
  s" u 0 1 0" +l meta  1 in-line s" n" name-in  2 in-line s" A" name-in  2 0 const-line
  s\" l {\"ie\":1,\"natVal\":\"5\"}" +l  1 1 thm-line  }lie  0 read-unit read-names @ array-size ;
lie{ meant-A                                         T{ names-of-n -> outcome-ok 1 }T
lie{ meant-A s" s 0 Nat" +l s" i 7 1 8" +l             T{ names-of-n -> outcome-ok 2 }T
lie{ meant-A s" s 0 Nat" +l s" i 7 0 1" +l             T{ names-of-n -> outcome-ok 2 }T
\ Let go: a check holds nothing after it.
: held-by ( -- n )
  live-blocks @ >r checked-made drop  recheck-free units-check-free units-let-go refusals-free
  live-blocks @ r> - ;
lie{ meant-A meant-hidT t-unit s" f 1" +l held-by drop
T{ held-by -> 0 }T
\ The words of the check asked alone: what a module's part or the file does not have.
: ->u ( -- cinfo ) s" u" hidT-proof ;
truth
T{ s" A" nm 0 box shown-in  s" t" nm handed-seen  s" t" nm unit-hides?  s" none" nm unit-hides?
   -> 0 0 false false }T
\ (Its theorem beside one of another name, and beside one that has no lines.)
: t-mine ( -- cinfo ) 0 unit@ unit-cinfos @ 0 array-uget-borrowed ;
T{ t-mine s" t" hidT-proof theorem-beside?  t-mine ->u theorem-beside?
   t-mine s" t" s" x" fv s" hidT" cst thm ci theorem-beside? -> true false false }T
\ (Beside one of its name and another type; one of its name and type is the same.)
T{ t-mine s" t" prop s" hidT" cst thm ci theorem-beside?  t-mine s" t" A s" A" cst thm ci theorem-beside?
   -> false true }T
\ Constants side by side in the stage: none of the name, and one after another's.
: staged-both ( c1 .. cn n -- ) staged-new exprs dup staged-cinfos ok? 0= abort" refused" dec ;
T{ s" t" hidT-proof ->u 2 staged-both  0 1 how-beside  0 1 same-beside? -> cmp-different false }T
T{ s" t" hidT-proof ->u s" t" hidT-proof 3 staged-both 0 1 how-beside  0 1 same-beside? -> cmp-equal true }T
\ A constant that is unsafe and none of Lean's stands apart; so does one that Lean has as an
\ auxiliary; a safe one does not.
T{ s" w" type0 A 0 def ci 1 staged-both  0 loose-beside?  s" w" type0 A 1 def ci 1 staged-both 0 loose-beside?
   -> true false }T
truth
T{ s" w" type0 A 0 def ci 1 beside drop 2drop 2drop 2drop
   s" w" type0 A 0 def ci 1 staged-both 0 loose-beside? -> true }T
\ What stands for a declaration that claims a refused one's place says sorry, any other not.
: sorry-true ( -- e ) sorry-type ;
T{ s" a" sorry-true 0 ax ci 1 staged-both  0 stand-for cinfo-val val-type app-args#
   s" a" A 0 ax ci 1 staged-both  0 stand-for cinfo-val val-type app-args# -> 2 0 }T
\ A text in a declaration needs Lean's words for texts, as a number needs Nat.
: names-of-s ( -- outcome u )
  s" u 0 1 0" +l meta  1 in-line s" n" name-in  2 in-line s" A" name-in  2 0 const-line
  s\" l {\"ie\":1,\"strVal\":\"x\"}" +l  1 1 thm-line  }lie  0 read-unit read-names @ array-size ;
lie{ meant-A                                         T{ names-of-s -> outcome-ok 1 }T
\ An old unit of two constants, one of which the finished unit does not have.
lie{ meant-A meant-hidT s" u 0 0 0" +l and-u t-unit  T{ first-state -> outcome-ok state-changed }T
\ Each allocation refused in turn: accepted, not checked or no text, never rejected.
: swept ( -- code )
  recheck-free refusals-free  made slab-data copied units-read 0= if exit-fault exit then
  ['] world-parts true units-check drop  s" t" verdict ;
T{ ' swept ' not-rejected? rt-internal-panic heap-throw-sweep nip -> 0 }T
\ The same with an old unit to compare with the finished one.
lie{ meant-A meant-hidT s" hidT" old-t t-unit s" f 1" +l
T{ ' swept ' not-rejected? rt-internal-panic heap-throw-sweep nip -> 0 }T

world{ ." bridge/units: done" cr bye
