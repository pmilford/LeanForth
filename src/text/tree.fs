\ Lean's syntax tree and messages, made from a LeanForth text, with the places of that
\ text (docs/design/LEANFORTH_TEXT.md, section 5, the duties 2 and 3). Untrusted: places
\ are for messages, and change no proof.
\
\ Lean's parser read the text that piece.fs made; its table of places says where each
\ token stands in the LeanForth text.
\   placing ( ictx xt -- )       xt ( -- ) with the InputContext (borrowed) of the whole
\       LeanForth text: the words below use it
\   tree-placed ( stx -- stx' )  each token, and each node over tokens of a word: the node
\       spans from its leftmost to its rightmost token, since in postfix the first is
\       often not the leftmost. Lean text kept as it stood keeps Lean's own nodes
\   error-at ( s from -- msg )   an error of Lean's at a byte offset, with the String s
\   error-placed ( ictx' msg -- msg' )  a parse error in the made text, whose InputContext
\       is ictx' (both borrowed); below what it says stands the line of the made text,
\       unless that is the user's own Lean text
\
\ Example: ictx [: stx tree-placed ;] placing   \ tests/text/lean.fs
\
\ State: one record in the task's context, tr, during placing. The walk recurses as deep
\ as the tree.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./piece.fs
require ../lib/text-run.fs
require ../rt/array.fs
require ../bridge/expr.fs
require ../bridge/kexc.fs

bridge-open
import: line-of-offset Lean.FileMap.toPosition ( map offset -- position )
import: offset-of-line Lean.FileMap.ofPosition ( map position -- offset )
import: message-text Lean.stringToMessageData ( s -- data )
text-open
begin-structure /placing
  field: tr-input        \ the InputContext of the LeanForth text (borrowed), or 0
end-structure
/placing context-record: tr
: input-string ( ictx -- s ) 0 ctor-get ;
: input-file ( ictx -- s ) 1 ctor-get ;
: input-map ( ictx -- map ) 2 ctor-get ;

\ ---- The tree. Syntax: missing (no object), node (info, kind, children), atom (info,
\ text), ident (info, raw text, name, meanings).
1 constant stx-node
: no-text ( offset -- substring )
  >r tr tr-input @ input-string counted r@ box r> box 0 ctor-3 ;
: info-at ( from to -- info )   \ SourceInfo.original, without blanks around the token
  {: from to :} from no-text from box to no-text to box 0 4 0 ctor-n ;
: original? ( info -- flag ) dup scalar? if drop false else obj-tag 0= then ;
: with-info ( stx info -- stx' )   \ (stx taken: its other fields are counted)
  swap {: stx :}  stx ctor-num-objs 1 ?do stx i ctor-get counted loop
  stx obj-tag stx ctor-num-objs 0 ctor-n  stx dec ;
\ The span of some tokens, and whether one of them is a word's.
: spans-joined ( from1 to1 words1? from2 to2 words2? -- from to words? )
  {: from1 to1 w1 from2 to2 w2 :} from1 from2 min to1 to2 max w1 w2 or ;
: no-span ( -- from to words? ) max-n 0 false ;
: info-span ( info -- from to words? )
  dup 1 ctor-get unbox dup place-at place-raw @ 0= >r text-place
  swap 3 ctor-get unbox text-end r> ;
: leaf-placed ( stx -- stx' from to words? )
  dup 0 ctor-get dup original? 0= if drop no-span exit then
  info-span {: from to w :}  from to info-at with-info  from to w ;
defer placed-with-span ( stx -- stx' from to words? )
: child-placed ( from to words? children stx -- from' to' words?' children' )
  counted placed-with-span {: children stx from to w :}
  from to w spans-joined  children stx array-push ;
: children-placed ( stx -- from to words? children )
  >r no-span mk-empty-array r> 2 ctor-get ['] child-placed array-each ;
: node-info ( stx from to words? -- info )   \ a node of Lean text alone keeps Lean's
  if info-at nip else 2drop 0 ctor-get counted then ;
: node-placed ( stx -- stx' from to words? )
  dup children-placed {: stx from to w children :}
  stx from to w node-info  stx 1 ctor-get counted  children stx-node ctor-3
  stx dec  from to w ;
:noname ( stx -- stx' from to words? )
  dup scalar? if no-span exit then
  dup obj-tag stx-node = if node-placed else leaf-placed then ; is placed-with-span
lf-text set-current
: tree-placed ( stx -- stx' ) placed-with-span drop 2drop ;

lf-text-private set-current
\ ---- Messages.
2 constant severity-error
7 constant data-compose          \ MessageData.compose
: position-at ( ictx offset -- position )
  box swap input-map counted over line-of-offset swap dec ;
: message-at ( data from -- msg )
  tr tr-input @ swap position-at {: data pos :}
  tr tr-input @ input-file counted pos 0 box s" " mk-string data 0 5 3 ctor-n
  severity-error swap 5 cells 1+ u8-field! ;
: line-around ( c-addr u offset -- c-addr' u' )
  {: a u offset :}  a offset lfa-line-begin {: from :}
  a u from /string 2dup text-line-end drop nip ;
: made-line+ ( s offset -- s' )
  >r s\" \nin the Lean text made from this place: " msg+ r> pc pc-made slab-data rot
  line-around msg+ ;
lf-text set-current
: error-at ( s from -- msg ) swap message-text swap message-at ;
lf-text-private set-current
: message-offset ( ictx' msg -- offset )
  1 ctor-get counted swap input-map swap offset-of-line unbox ;
: made-line-told ( data offset -- data' )
  s" " mk-string swap made-line+ message-text data-compose ctor-2 ;
lf-text set-current
: error-placed ( ictx' msg -- msg' )
  dup 4 ctor-get counted -rot message-offset {: offset :}
  offset place-at place-raw @ 0= if offset made-line-told then
  offset text-place message-at ;
: placing ( i*x ictx xt -- j*x )
  swap tr tr-input cell-with ;
text-close
bridge-close
base !   \ the BASE this file was loaded with
