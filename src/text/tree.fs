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
require ./own-forms.fs
require ../lib/name-table.fs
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
: node? ( stx -- flag ) stx-node tagged? ;
: file-text ( -- s ) tr tr-input @ input-string ;
: stretch ( from to -- substring )
  2>r file-text counted 2r> box swap box swap 0 ctor-3 ;
\ SourceInfo.original: the token from .. to, blanks behind it to end, none before it.
: info-of ( from to end -- info )
  {: from to end :}  from dup stretch from box  to end stretch to box  0 4 0 ctor-n ;
: info-at ( from to -- info ) dup info-of ;   \ without blanks around the token
: substring-text ( substring -- c-addr u )
  dup 0 ctor-get string-text drop over 1 ctor-get unbox +
  swap dup 2 ctor-get unbox swap 1 ctor-get unbox - ;
\ Behind a token of a Lean text its blanks and comments stay as Lean's parser had them,
\ where they stand so in the file: a macro can read them (the text between two tags of
\ ProofWidgets). to' is where they end, to when they do not.
: blanks-end ( info to -- to' )
  swap 2 ctor-get substring-text {: to a u :}
  file-text string-text to /string a u string-prefix? if to u + else to then ;
: original? ( info -- flag ) 0 tagged? ;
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
  dup info-span {: info from to w :}
  from to  w if to else info to blanks-end then info-of with-info  from to w ;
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

\ Lean's own places of the tokens and nodes, told to piece.fs (before tree-placed), and
\ of each sign which node has it as its own: a list that has no kind (null, group) is a
\ part of the node around it, and so is a node of one token (the → of tfae_have 1 → 2).
lf-text-private set-current
defer told-span ( stx -- from to )   \ max-n 0 of nothing
: leaf-place ( leaf -- from to )   \ max-n 0 of one that no text has
  0 ctor-get dup original? 0= if drop max-n 0 exit then
  dup 1 ctor-get unbox swap 3 ctor-get unbox ;
3 constant stx-ident
: leaf-told ( stx -- from to )
  dup obj-tag stx-ident = swap leaf-place {: name? from to :}
  to if from to name? token-met then  from to ;
\ (The whole name: a notation of the file can be called A.subst. The last part is asked
\ first, for the names are made anew.)
: named-so? ( name c-addr u -- flag )
  3dup dotted-last last-part? if name-is? else 2drop drop false then ;
: nameless? ( stx -- flag )
  dup node? 0= if drop false exit then
  1 ctor-get dup s" null" named-so? swap s" group" named-so? or ;
: child-told ( from to stx -- from' to' )
  dup nameless? swap told-span {: listed? from to :}
  listed? 0= from to < and if from to unit-told then  to max swap from min swap ;
: children-told ( stx -- from to )
  max-n 0 rot 2 ctor-get ['] child-told array-each ;
: children# ( stx -- n ) dup node? if 2 ctor-get array-size else drop 0 then ;
: sole-leaf ( stx -- stx' )   \ what is in nodes of one part
  begin dup children# 1 = while 2 ctor-get 0 array-get-core repeat ;
: one-token? ( stx -- flag ) sole-leaf dup scalar? swap node? or 0= ;
\ Each sign of the node over from .. to, told with xt ( from to p -- flag ), piece.fs.
\ (Lean has leaves of no length too, its hygieneInfo, where the next token begins.)
: leaf-sign ( from to xt leaf teller -- from to xt )
  >r leaf-place over <= if drop rdrop exit then
  {: from to xt at :}  at from to xt r> execute  from to xt ;
defer signs-told ( from to xt stx -- from to xt )
: child-signs ( from to xt stx -- from to xt )
  dup scalar? if drop exit then
  dup node? 0= if ['] sign-told leaf-sign exit then
  dup nameless? if signs-told exit then
  dup one-token? if sole-leaf ['] lone-sign-told leaf-sign else drop then ;
:noname ( from to xt stx -- from to xt )
  2 ctor-get ['] child-signs array-each ; is signs-told
\ What says whether a sign of that node is right. f + 1 with + a value too is also an
\ application, where + has no values; a ▸ b ▸ c is one node of Lean's, and so is h : a = b
\ behind generalize.
: sign-check ( stx -- xt )
  1 ctor-get dup s" Lean.Parser.Term.app" named-so? if drop ['] argument? exit then
  dup s" Lean.Parser.Term.subst" named-so? if drop ['] spans-rest? exit then
  s" Lean.Parser.Tactic.generalizeArg" named-so? if ['] spans-end? else ['] spans? then ;
: signs-asked ( from to stx -- from to )
  dup sign-check swap signs-told drop ;
\ (Lean puts together the kinds of $x and $(v) itself: term.antiquot, antiquotNestedExpr.)
: antiquoted? ( from kind -- flag )
  dup ends-in-text? 0= if 2drop false exit then
  name-last string-text s" antiquot" string-prefix? 0= if drop false exit then
  made-char dup [char] $ = swap [char] ( = or ;
: kind-told ( from to stx -- )
  1 ctor-get {: from to kind :}  kind dependent-form? binds-told
  from to  kind takes-on?  kind own-form? from kind antiquoted? or  form-told ;
: node-told ( stx -- from to )
  dup nameless? if children-told exit then
  node-opened {: stx outer :}  stx children-told
  2dup stx kind-told  stx signs-asked  outer node-closed ;
:noname ( stx -- from to )
  dup scalar? if drop max-n 0 exit then
  dup obj-tag stx-node = if dup nameless? 0= swap node-told rot else leaf-told true then
  over and if 2dup node-met then ; is told-span
lf-text set-current
: tree-told ( stx -- ) told-span 2drop ;

lf-text-private set-current
\ ---- What a declaration's statement binds itself, at its beginning.
: child-of ( stx i -- stx' )   \ a missing one (no object) when there is none
  over node? 0= if 2drop 0 box exit then
  swap 2 ctor-get 2dup array-size < if swap array-get-core else 2drop 0 box then ;
: kind-is? ( stx c-addr u -- flag )
  {: stx a u :}  stx node? if stx 1 ctor-get a u last-part? else false then ;
: kind-under? ( stx prefix-addr prefix-u c-addr u -- flag )   \ Term and paren
  {: stx b v a u :}
  stx a u kind-is? if stx 1 ctor-get 0 ctor-get b v last-part? else false then ;
\ Tables by kind: a row ( table xt "kind" -- ), what a table has for a node's kind.
: kind-text ( node -- c-addr u )
  1 ctor-get dup ends-in-text? if name-last string-text else drop s" " then ;
: has-words ( table xt "kind" -- ) swap parse-name rot name-entry , ;
: kind-value ( stx table -- x | 0 )
  over node? if >r kind-text r> name-table-value else 2drop 0 then ;
\ The first leaf that xt ( leaf -- flag ) accepts.
defer leaf-seek ( xt leaf|0 stx -- xt leaf'|0 )
:noname ( xt leaf|0 stx -- xt leaf'|0 )
  over if drop exit then  dup scalar? if drop exit then
  dup node? if 2 ctor-get ['] leaf-seek array-each exit then
  nip 2dup swap execute 0= if drop 0 then ; is leaf-seek
: first-leaf ( stx xt -- leaf | 0 ) swap 0 swap leaf-seek nip ;
: atom-is? ( leaf c-addr u -- flag )
  {: leaf a u :}  leaf obj-tag stx-ident = if false exit then
  leaf 1 ctor-get string-text a u compare 0= ;
: any-leaf ( leaf -- true ) drop true ;
\ xt ( i*x leaf -- j*x ) on each leaf, in order.
: leaves-each ( i*x xt stx -- j*x )
  dup scalar? if 2drop exit then  dup node? 0= if swap execute exit then
  2 ctor-get {: xt children :}
  children array-size 0 ?do xt children i array-get-core recurse loop ;
: ident? ( stx -- flag ) stx-ident tagged? ;
: leaf-text ( leaf -- c-addr u )
  dup 1 ctor-get swap ident? if substring-text else string-text then ;
: name-leaf? ( leaf -- flag ) dup obj-tag stx-ident = swap s" _" atom-is? or ;
\ Whether a term holds a `·` that the parentheses around it make a function of.
: children-each ( stx xt -- )   \ xt ( child -- )
  {: stx xt :} stx children# 0 ?do stx i child-of xt execute loop ;
: any-child? ( stx xt -- flag )   \ xt ( child -- flag )
  {: stx xt :}  stx children# 0 ?do
    stx i child-of xt execute if true unloop exit then loop  false ;
\ (Lean's isCDotBinderKind: a `·` in these makes a function there and no further out.)
name-table: dot-holders   dot-holders these-names paren typeAscription tuple
: holds-cdots? ( stx -- flag ) dot-holders kind-value 0<> ;
defer cdot-in? ( stx -- flag )
:noname ( stx -- flag )
  dup s" cdot" kind-is? if 0 child-of node? 0= exit then   \ (else a tactic's bullet)
  dup holds-cdots? if drop false else ['] cdot-in? any-child? then ; is cdot-in?
\ A term in parentheses. (Levels, patterns and steps have parentheses of their own.)
: pair? ( stx -- flag )   \ of a term, or of a universe
  dup s" Term" s" paren" kind-under? swap s" Level" s" paren" kind-under? or ;
\ Where it begins, -1 for one without a place. (Its `(` is a node of Lean's, not a leaf.)
: pair-place ( stx -- offset )
  0 child-of ['] any-leaf first-leaf dup if leaf-place drop else drop -1 then ;
: two-children ( stx -- c0 c1 ) dup 0 child-of swap 1 child-of ;
: pattern-pair? ( stx -- flag ) s" rcasesPat" s" paren" kind-under? ;
\ Lean wraps each pattern of rcases twice, for a type and for bars that are not there.
: wrapped-pattern? ( stx -- flag )
  dup s" rcasesPatLo" kind-is? if 1 child-of children# 0= exit then
  dup s" rcasesPatMed" kind-is? if 0 child-of children# 1 = else drop false then ;
: pattern-within ( stx -- stx' )
  0 child-of dup s" null" kind-is? if 0 child-of then ;
: unwrapped-pattern ( stx -- stx' ) begin dup wrapped-pattern? while pattern-within
  repeat ;
: unwrapped ( stx -- stx' ) begin dup s" paren" kind-is? while 1 child-of repeat ;
: binds-first? ( stx -- flag )
  dup s" depArrow" kind-is? if drop true exit then
  ['] any-leaf first-leaf dup 0= if exit then
  dup s" ∀" atom-is? swap s" forall" atom-is? or ;
\ The statement in the tree of a theorem or def, or a missing one. Lean's parser: the
\ declaration's second part, its third (the signature), that one's second, behind the `:`.
: statement-node ( stx -- stx' )
  1 child-of 2 child-of 1 child-of
  dup s" null" kind-is? if 0 child-of then  1 child-of ;
lf-text set-current
\ The first name that the statement itself binds (∀ x, or {x : T} -> ), a Name, borrowed;
\ 0: it begins otherwise, or with a variable without a name.
: bound-first ( stx -- name | 0 )
  statement-node unwrapped dup binds-first? 0= if drop 0 exit then
  ['] name-leaf? first-leaf dup 0= if exit then
  dup obj-tag stx-ident = if 2 ctor-get else drop 0 then ;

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
