\ The commands of a Lean text converted (converter slices 1b and 1c;
\ docs/user/CONVERT.md). syntax/module.fs's parse-each hands over each
\ command; a theorem is converted whole into cv-out and given to the
\ sink, or not, and a comment line says why; an instance is refused (no
\ LeanForth word declares one); any other command holds no theorem and
\ converts to nothing. Past `X in`: a theorem converts when X sets an
\ option of the linters or the doc format (set_option linter.* or
\ doc.verso), which leave the theorem's term as it is; after any other
\ X it is refused there. The modifiers (Lean's declModifiers): the doc
\ comment dropped; attributes, on a theorem the library holds, named in
\ a comment line and not written; public dropped and protected written
\ (the constant's name stays); private refused (Lean names the constant
\ otherwise, mkPrivateName); the rest refused by convert/forms.fs's row.
\ The name (Lean's mkDeclName and expandDeclNamespace?): A.b in the
\ namespace P is P.A.b, its names resolved in P.A; _root_.N is N, written
\ in no namespace, its names resolved in P.
\ convert-text ( c-addr u -- outcome ) converts each theorem of a Lean text
\ (rewritten in place, as parse-each does) and gives parse-each's
\ outcome: a theorem converted goes to the xt at cv cv-sink ( c-addr u
\ -- ) as LeanForth text, one not converted is a comment line there and
\ a line to the xt at cv cv-tell ( c-addr u -- ); cv cv-decl holds a full
\ name to convert that declaration alone (0 0: all); cv cv-spaces an xt
\ ( c-addr u -- flag ), Lean's isNamespace, to resolve each open's
\ namespace as Lean does (parse-each-in), or 0: as written. convert-counts ( --
\ converted refused found ) after it. Untrusted. State: the context's
\ record (convert/convert.fs).

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ./forms.fs

\ ---- Names: the declaration's identifier (an instance may have none),
\ its full name, the namespace its names resolve in, the one around it.
: cv-instance? ( stx -- flag ) s" Lean.Parser.Command.instance" cv-kind? ;
: cv-decl-ident ( decl -- ident | 0 )
  1 stx-arg dup cv-instance? if 3 stx-arg cv-opt else 1 stx-arg then
  dup if 0 stx-arg then ;
: cv-qualified ( t-addr t-u -- c-addr u ) parse-namespace 2swap cv-join ; \ P.T, not kept
: cv-full-name ( ident -- c-addr u ) \ Lean's mkDeclName: P.b, or N for _root_.N
  cv-text 2dup rn-rooted? if 7 /string else cv-qualified then ;
: cv-body-ns ( ident -- c-addr u ) \ P.A for A.b (kept), P for b and _root_.N
  cv-text 2dup rn-rooted? if 2drop parse-namespace exit then
  dotted-parent dup if cv-qualified cv-keep else 2drop parse-namespace then ;
: cv-around ( ident -- c-addr u ) cv-text rn-rooted? if 0 0 else parse-namespace then ;
: cv-wanted? ( decl -- flag ) \ every declaration, or the one --decl names
  cv cv-decl @ 0= if drop true exit then cv-decl-ident ?dup 0= if false exit then
  cv-full-name cv cv-decl 2@ compare 0= ;

\ ---- The modifiers; the protected flag for the theorem.
: cv-visibility ( mods -- )
  2 stx-get cv-opt dup s" Lean.Parser.Command.private" cv-kind? 0=
  c" a private theorem" cv-must drop ;
: cv-attr-name ( instance -- ) 1 stx-arg stx-head cv-text s"  " cv-emit cv-emit ;
: cv-attributes ( decl attrs -- decl ) \ a library theorem's, named in a comment line
  over cv-decl-ident cv-full-name cv-const?
  c" attributes on a theorem the library lacks" cv-must
  cv-line s" \ Lean's attributes, not written:" cv-emit
  1 stx-get ['] cv-attr-name cv-each ;
: cv-mods ( decl -- decl protected? )
  dup 0 stx-arg dup cv-write dup cv-visibility
  1 stx-get cv-opt ?dup if cv-attributes then dup 0 stx-arg 3 stx-get cv-absent? 0= ;

\ ---- A theorem: converted whole into cv-out and given to the sink.
: cv-start ( -- )
  0 cv-out slab-cut 0 cv-locals slab-cut 0 cv-argv slab-cut 0 cv-univs slab-cut
  0 cv-nameds slab-cut
  0 cv-names-back 0 cv cv-indent ! 0 cv cv-from ! 0 lf-pf-column ! false cv cv-stating !
  0 cv cv-set-why ! ;
: cv-setup ( decl -- decl ns-addr ns-u ) \ cv-ns set; the namespace of the lines around
  dup cv-decl-ident dup cv-full-name cv-full! dup cv-body-ns cv cv-ns 2! cv-around ;
: cv-ns-line ( ns-addr ns-u word -- ) \ namespace N or end N, for a namespace
  over if cv-line count cv-pair else drop 2drop then ;
: cv-declaration ( decl -- ) cv-mods swap 1 stx-arg cv-theorem ;
: cv-in-namespace ( decl ns-addr ns-u -- )
  2dup c" namespace" cv-ns-line 2>r cv-declaration 2r> c" end" cv-ns-line ;
: cv-sunk ( c-addr u -- ) cv cv-sink @ execute ;
\ A theorem in a scope that sets an attribute for itself (Lean's
\ attribute [local instance] .., local instance: what it elaborates with
\ changes, and no LeanForth word sets one) or after an open Lean refuses
\ stops, for the reason syntax/module.fs gives; where only the simp set
\ changes (attribute [local simp] .., [-simp]), at a step that reads it,
\ but simp's words, which take a plain change as arguments (forms.fs).
: cv-scope-plain ( decl -- decl )
  parse-scope-why dup parse-simp-why = if cv cv-set-why ! exit then
  ?dup if over swap cv-stop then
  parse-simp-count if parse-simp-why cv cv-set-why ! then ;
: cv-filed-whole ( decl -- decl ) \ every declaration before it kept
  cv cv-filed-lost @ if dup c" a declaration before it that the converter did not keep"
  cv-stop then ;
: cv-convert ( in decl -- ) \ in: the X of an `X in` before it that changes it, or 0
  swap ?dup if c" a command before in" cv-stop then cv-start cv-filed-whole cv-scope-plain
  cv-setup cv-in-namespace cv-line cv-out slab-data cv-sunk 1 cv cv-done +! ;
: cv-instance ( in decl -- ) \ no LeanForth word declares one
  nip c" an instance declaration" cv-stop ;

\ ---- A refusal: a comment line in the sink, and told.
: cv-note ( c-addr u -- ) \ into cv-names, which needs no memory: a refusal's line
  cv-names-most cv-names-at - min tuck cv-top swap move cv cv-names-used +! ;
: cv-at-kind ( stx -- ) \ the form, or the token, where the theorem stopped
  s"  (" cv-note dup cv-node? if cv-kind cv-note else dup cv-ident?
  if s" identifier " else s" token " then cv-note cv-text cv-note then s" )" cv-note ;
: cv-at-pos ( stx -- ) \ a node's place is its first token's, if it has one
  dup cv-node? if stx-head dup 0< if drop exit then then
  s"  at " cv-note stx-range drop ps-line-col swap u>decimal cv-note s" :" cv-note
  u>decimal cv-note ;
: cv-ns-note ( -- ) parse-namespace dup if cv-note s" ." cv-note else 2drop then ;
: cv-name-note ( ident -- ) \ its full name, as cv-full-name gives it
  cv-text 2dup rn-rooted? if 7 /string else cv-ns-note then cv-note ;
: cv-who ( decl -- ) cv-decl-ident ?dup if cv-name-note else s" instance" cv-note then ;
: cv-where ( -- ) cv cv-at @ ?dup if dup cv-at-kind cv-at-pos then ;
: cv-told ( -- ) \ the refusal's line: told without its \, and to the sink
  cv cv-names cv-names-at 2dup 2 /string cv cv-tell @ execute cv-sunk s\" \n" cv-sunk ;
: cv-refusal ( decl -- )
  0 cv-names-back s" \ not converted: " cv-note cv-who s" : " cv-note
  cv cv-why @ count cv-note cv-where cv-told 1 cv cv-refused +! ;

\ ---- The commands.
: cv-caught ( in decl code -- ) \ a refusal reported; another THROW passed on
  dup cv-throw <> if throw then drop nip cv-refusal ;
: cv-try ( in decl xt -- ) \ xt ( in decl -- ) on a declaration wanted (implicit.fs)
  over cv-wanted? 0= if drop 2drop exit then
  1 cv cv-found +! cv-tries ?dup if cv-caught else 2drop then ;
: cv-quiet? ( c-addr u -- flag ) \ an option that leaves the term as it is
  2dup s" doc.verso" compare 0= if 2drop true exit then
  7 min s" linter." compare 0= ;
: cv-blocker ( in stx -- in' ) \ the first X of an `X in` that is no quiet set_option
  over if drop exit then nip 0 stx-arg
  dup s" Lean.Parser.Command.set_option" cv-kind? if dup 1 stx-arg cv-text cv-quiet?
    if drop 0 then then ;
: cv-past-in ( cmd -- in cmd' ) \ the command after every `X in`
  0 swap begin dup s" Lean.Parser.Command.in" cv-kind?
  while tuck cv-blocker swap 2 stx-arg repeat ;
: cv-declared-xt ( decl -- xt | 0 ) \ what a declaration is converted by
  1 stx-arg dup s" Lean.Parser.Command.theorem" cv-kind? if drop ['] cv-convert exit then
  cv-instance? if ['] cv-instance else 0 then ;
: cv-decl-run ( in decl -- ) dup cv-declared-xt ?dup if cv-try else 2drop then ;
\ A declaration's full name kept after it (convert.fs's cv-filed), unless
\ the library holds it, as Lean's environment holds it from then on; one
\ longer than the names' room is lost (cv-filed-lost).
: cv-filed-name ( decl -- )
  0 cv-names-back cv-decl-ident dup cv-ident? 0= if drop exit then
  cv-full-name 2dup cv-const? if 2drop else cv-filed-keep then ;
: cv-filed+ ( decl -- )
  ['] cv-filed-name catch ?dup if dup cv-throw <> if throw then 2drop cv-filed-lose then ;
: cv-command ( cmd -- ) \ parse-each's xt
  cv-past-in dup s" Lean.Parser.Command.declaration" cv-kind? 0= if 2drop exit then
  dup >r cv-decl-run r> cv-filed+ ;
: cv-file-start ( -- ) \ no theorem counted, no declaration kept
  0 cv cv-done ! 0 cv cv-refused ! 0 cv cv-found !
  0 cv-filed slab-cut false cv cv-filed-lost ! ;
: convert-text ( c-addr u -- outcome )
  cv-file-start lf-print-settings 2>r ['] cv-put 0
  lf-print-setup ['] cv-command cv cv-spaces @ ['] cv-local-simp-name
  ['] parse-each-with catch 2r> lf-print-setup throw ;
: convert-counts ( -- converted refused found )
  cv cv-done @ cv cv-refused @ cv cv-found @ ;

base !   \ the BASE this file was loaded with
