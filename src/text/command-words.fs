\ The commands of a Lean file beside its declarations, in the words of command.fs:
\ sections, open, alias, attribute, `... in ...` (docs/user/LF_TEXT.md). Untrusted, as
\ words.fs, whose forms these are.
\
\ State: the record of words.fs.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./hole-words.fs
require ./scope-tree.fs

bridge-open
text-open
lf-text-private set-current

\ ---- Commands of one line.
: ?name-out ( stx -- )   \ a name, or `_` where there is none
  dup leaves# 1 > ?words
  dup leaves# if ['] leaf-out swap leaves-each else drop s" _" word-out then ;
: namespace-out ( stx -- ) dup 0 child-of leaf-out  1 child-of leaf-out ;
command-forms ' namespace-out has-words namespace
: section-out ( stx -- )
  dup 0 child-of ['] leaf-out swap leaves-each
  dup 1 child-of leaf-out  2 child-of ?name-out ;
command-forms ' section-out has-words section
: end-command ( stx -- ) dup 0 child-of leaf-out  1 child-of ?name-out ;
command-forms ' end-command has-words end
: attribute-command ( stx -- )
  s" attribute[" word-out  dup 2 child-of ['] attribute-out items-each  s" ]" word-out
  4 child-of given-names  s" end attribute" word-out ;
command-forms ' attribute-command has-words attribute
\ alias a := h; and alias ⟨a, b⟩ := h.
: alias-value ( stx -- )
  s" :=" word-out  lone-name-out ;
: ended-in-line ( c-addr u -- )   \ end NAME, in this line or both in the next
  2dup utf8-count 4 + ?fits  s" end" word-out word-out ;
: alias-out ( stx -- )
  dup 0 child-of modifiers-out  dup 1 child-of leaf-out
  dup 2 child-of leaf-text ?one-name 2dup word-out
  rot 4 child-of alias-value  ended-in-line ;
command-forms ' alias-out has-words alias
: aliases-out ( stx -- )
  dup 0 child-of modifiers-out  s" alias[" word-out  dup 3 child-of given-names
  dup 5 child-of given-names
  s" ]" word-out  8 child-of alias-value  s" alias" ended-in-line ;
command-forms ' aliases-out has-words aliasLR
: option-out ( stx -- )
  dup 2 child-of leaves# ?words  ['] leaf-out swap leaves-each ;
command-forms ' option-out has-words set_option
: some-names-out ( c-addr u names -- )   \ open A, open[ A B ]
  >r word-out  r@ leaves# 1 = if ['] leaf-out r> leaves-each exit then
  s" [" out+  ['] leaf-out r> leaves-each  ['] list-closed say ;
: bracketed-names ( c-addr u names -- ) -rot word-out given-names s" ]" word-out ;
: names-at-out ( stx k c-addr u -- ) 2swap child-of bracketed-names ;
: open-only-out ( stx -- )   \ A ( b c )
  dup 0 s" open[" names-at-out  2 s" only[" names-at-out ;
: open-hiding-out ( stx -- )   \ A hiding b c
  dup 0 s" open[" names-at-out  2 s" hiding[" names-at-out ;
: open-simple-out ( stx -- )
  [: leaf-text open-noted ;] over leaves-each  s" open" rot some-names-out ;
: open-scoped-out ( stx -- )
  [: leaf-text scoped-noted ;] over 1 child-of leaves-each
  1 s" open-scoped[" names-at-out ;
name-table: open-forms   \ xt ( stx -- )
open-forms ' open-simple-out has-words openSimple
open-forms ' open-only-out has-words openOnly
open-forms ' open-scoped-out has-words openScoped
open-forms ' open-hiding-out has-words openHiding
: open-out ( stx -- ) 1 child-of dup open-forms form-in execute ;
command-forms ' open-out has-words open
: export-out ( stx -- )   \ export A (b c)
  dup 1 s" export[" names-at-out  3 s" only[" names-at-out ;
command-forms ' export-out has-words export
: names-command-out ( stx -- ) dup 0 child-of leaf-text rot 1 child-of some-names-out ;
command-forms ' names-command-out has-words universe
: decl-doc-out ( stx -- )   \ /-- text -/ add_decl_doc f
  dup 0 child-of stx-text out+ 0 fresh-line
  dup 1 child-of leaf-out  2 child-of leaf-text ?one-name word-out ;
command-forms ' decl-doc-out has-words addDocString
command-forms ' names-command-out has-words include
command-forms ' names-command-out has-words assertNotExists
command-forms ' names-command-out has-words assertNotImported
: variables-command ( stx -- )
  dup 0 child-of leaf-text 2dup word-out  rot 1 child-of variables-out  end-word-out ;
command-forms ' variables-command has-words variable
: omit-out ( stx -- )   \ omit [Foo a] is written as variable is, omit h k as include
  dup 1 child-of ['] node? any-child?
  if variables-command else 1 s" omit[" names-at-out then ;
command-forms ' omit-out has-words omit
\ c in d: c stands before d, whose names are its own, but for those that c gives.
: names-before-in ( stx -- )   \ by `variable .. in`
  none-taken  dup s" variable" kind-is? if ['] local+ swap variables-told else drop then
  locals-outer ;
: in-command ( stx -- )
  dup 0 child-of ['] command-form in-words-or-lean  s" in" word-out
  dup 0 child-of names-before-in  2 child-of dup 0 line-for command-form ;
command-forms ' in-command has-words in
: comment-command ( stx -- ) stx-text in-words 0= ?words ;
command-forms ' comment-command has-words moduleDoc
text-close
bridge-close
base !   \ the BASE this file was loaded with
