\ Whether Lean read a command of a LeanForth text as its words say it (docs/design/
\ LEANFORTH_TEXT.md, "What Lean read, back in words"). Untrusted: it can refuse a text and
\ cannot make a theorem valid.
\
\ The words were put together by what the reader knows, and Lean's parser read the text
\ made of them by all notations that are open: a file can give a sign, a name or a `,` a
\ second meaning. So Lean's tree of the command goes back into words, as `convert` writes
\ them, the reader reads these, and both must have one shape (shape.fs). What the writer
\ has no words for it writes as Lean text, which has another shape than words; and a kind
\ of node that a file made is none that it has words for (own-kinds.fs), but those of its
\ signs: how many of its nodes these told of is counted, and must be all.
\
\   comes-round ( stx -- place | -1 )   stx: Lean's tree of the command that was read
\       last, as the parser gave it, once tree-told has told its places. -1: it says the
\       same; else the first token of the words that is not in Lean's reading so, by its
\       number (place-nth). The command stands read as it did before, but its tokens are
\       to be told again.
\   words-again ( -- c-addr u )   the words that the last call wrote; command-said
\       ( -- c-addr u ) those of the text
\
\ Example:  of  x 2 + 3 *  Lean's tree of x + 2 * 3 gives  x 2 3 * +, and the place of x
\
\ State: one record in the task's context, rn: a second writer beside that of `convert`,
\ which can be at work on its own text, and the two shapes, whose slabs live as long as
\ the context does. Cost: the command is written
\ once and read twice; the text before it is copied, for a notation in it can have made a
\ name a sign.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./grammar-words.fs
require ./shape.fs
require ../lib/bounds.fs

bridge-open
text-open
lf-text-private set-current
begin-structure /round
  /writing +field rn-writing   \ write.fs's record and words.fs's of the second writer:
  /wording +field rn-wording   \ they change places with wr and ww while it writes
  /shape +field rn-said        \ the shape of the command as the text has it
  /shape +field rn-back        \ and of what the writer made of Lean's tree
end-structure
/round context-record: rn

\ ---- The second writer.
: writers-exchanged ( -- )
  wr rn rn-writing /writing cells-exchanged  ww rn rn-wording /wording cells-exchanged ;
: first-writer-back ( from -- ) drop writers-exchanged ;

\ ---- Lean's tree in words, behind the text that stands before the command.
: text-parsed ( -- c-addr u ) pc pc-made slab-data ;   \ what Lean read
\ (A fault of the writer ends the run here: no text is refused for what is not its own.)
: lean-instead ( from -- ) fault-taken throw  text-back  text-parsed 0 in-lean ;
: written-again ( stx from -- )
  {: stx from :}  text-new  rd rd-text 2@ drop from header-out
  pairs-forgotten  ww ww-again on
  stx text-parsed command-words 0= if from lean-instead then ;
: shape-read ( from -- )   \ of the words just written; none if they cannot be read
  rn rn-back shape-none
  text-made rot command-read text-command = if
    command-text 2drop  rn rn-back shape-of then ;
: written-and-read ( stx from -- ) tuck written-again shape-read ;
\ The command as it was, and its text of the same length: operands-closed is not touched.
: read-again ( c-addr u from -- ) command-read drop  command-text 2drop ;
: all-told? ( stx -- flag )   \ no form of the file's own is in it that no word tells of
  strange# strange-told# = ;
lf-text set-current
: comes-round ( stx -- place | -1 )
  rn rn-said shape-of  rd rd-text 2@ rd rd-begun @ {: stx a u from :}
  stx from writers-exchanged  ['] written-and-read ['] first-writer-back finally
  a u from read-again  rn rn-said rn rn-back first-apart
  dup 0< if stx all-told? 0= if drop 0 then then ;
: command-said ( -- c-addr u )   \ as the text has it, with the comments before it
  rd rd-begun @ read-to span lfa-trim ;
: words-again ( -- c-addr u )
  rn rn-writing wr-out slab-data rd rd-begun @ /string ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
