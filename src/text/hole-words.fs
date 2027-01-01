\ Texts with values in them, of a Lean file as words of a LeanForth text: x s!"{_}_def"
\ for s!"{x}_def" (docs/user/LF_PROGRAMS.md). The way back is holes.fs. Untrusted, as
\ words.fs, whose words these are.
\
\ State: the records of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./quotation-words.fs

bridge-open
text-open
lf-text-private set-current
\ Lean's node has the pieces of the text with a value between each two.
: with-holes? ( stx -- flag ) s" interpolatedStrKind" kind-is? ;
: hole-values-out ( stx -- )
  {: t :}  t children# 1 ?do t i child-of operand-out 2 +loop ;
\ (Nobody registers the kind of such a piece in Lean: it is known by its place.)
: piece-said ( s lit -- s' ) dup node-said  0 child-of leaf-text msg+ ;
: text-said ( stx -- s )   \ { _ and } where a value stands
  {: t :}  s" " msg-new  t children# 0 ?do
    i if s" _" msg+ then  t i child-of piece-said 2 +loop ;
: holed-text-out ( stx c-addr u -- )   \ what stands before the quote
  2>r text-said dup string-text 2r> msg-new -rot msg+ swap dec
  dup string-text word-out dec ;
: signed-text-out ( stx -- )   \ s!".."
  dup 1 child-of dup hole-values-out  swap 0 child-of leaf-text holed-text-out ;
term-forms ' signed-text-out has-words termS!_
term-forms ' signed-text-out has-words termM!_
term-forms ' signed-text-out has-words termF!_
\ A word, and a text or a message: throwError "..", m throwError_.
: message-values ( stx -- ) dup with-holes? if hole-values-out else above-out then ;
: message-text ( stx -- )   \ behind the word; a message that is a value has none
  dup with-holes? if s" " holed-text-out else drop then ;
: message-out ( stx c-addr u -- )
  {: t a u :}  t message-values  a u word-out
  t with-holes? 0= if s" _" out+ then  t message-text ;
: throw-out ( stx -- ) dup 1 child-of swap head-text message-out ;
term-forms ' throw-out has-words termThrowError__
: throw-at-out ( stx -- )
  dup 1 child-of operand-out  dup 2 child-of swap head-text message-out ;
term-forms ' throw-at-out has-words termThrowErrorAt____
: panic-out ( stx -- )   \ panic! "..", a plain text
  1 child-of dup s" str" kind-is? if s" panic!" word-out term-out exit then
  above-out s" panic!_" word-out ;
term-forms ' panic-out has-words panic
: trace-out ( stx -- )   \ do-trace[ c ] ".."
  {: t :}  t 3 child-of dup message-values
  with-holes? if s" do-trace[" else s" do-trace_[" then word-out
  t 1 child-of leaf-text ?one-name word-out  ['] list-closed say
  t 3 child-of message-text ;
act-forms ' trace-out has-words doElemTrace[_]__
: dbg-out ( stx -- ) 1 child-of s" do-dbg_trace" message-out ;
act-forms ' dbg-out has-words doDbgTrace
text-close
bridge-close
base !   \ the BASE this file was loaded with
