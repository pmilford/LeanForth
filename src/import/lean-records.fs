\ The records of a Lean export in lean4export's format 3.1.0, as LeanForth
\ writes them: one JSON text a line, each object's keys in Lean's order
\ (sorted: the JSON writer's sorted mode refuses any other order) and
\ strings escaped as Lean's Json.compress escapes them (jw-lean). The
\ record layer of LeanForth's two writers of exports, the authoring words'
\ (author/export.fs, from the term store) and the kernel bridge's
\ (bridge/export.fs, from Lean's Expr objects), so that both frame each
\ line, place each expression's index and spell each enumeration one way.
\ Each writer numbers names, levels and expressions itself and writes a
\ record's members in key order; this layer knows no store. The reader is
\ import/ndjson.fs; the format is docs/development/NDJSON_READER.md's
\ ("The exporter's format"). Untrusted: a wrong record is a different
\ claim, which the importer stage reads as it reads any export and the
\ kernel checks as it is. LeanForth-specific: Lean's export format.
\
\ The run. lrw-start ( sink -- ): sink ( c-addr u -- outcome ) is given
\ each line, without its line feed; the run's outcome is ok. lrw-outcome
\ ( -- outcome ) is then the first refusal, or ok: the sink's, the JSON
\ writer's (invalid for text that is not UTF-8, a key out of order, a call
\ out of order), full when a line finds no heap (its buffer grows: a line
\ has no limit of its own, as in Lean's exporter), invalid for
\ an enumeration code out of range, or one a writer records with
\ lrw-refuse ( outcome -- ). After a refusal no line reaches the sink.
\ Lines:
\   lrw-meta ( -- )                   the metadata, exporter leanforth
\   lrw-record ( u c-addr u -- ) ... lrw-end ( -- )
\       a line {"KEY":u, ...}: a name's ("in") or a level's ("il")
\   lrw-name-str ( in pre c-addr u -- ) lrw-name-num ( in pre i -- )
\   lrw-succ ( il l -- ) lrw-param ( il name -- )
\   lrw-max ( il l1 l2 -- ) lrw-imax ( il l1 l2 -- )
\   lrw-expr ( ie c-addr u -- ) ... lrw-expr-end ( -- )
\       an expression's line: its node's key and value, and "ie" before
\       or after it by Lean's key order (app, bvar, const, forallE come
\       before "ie"); lrw-expr-open ... lrw-expr-close when the value is
\       an object
\   lrw-sort ( ie l -- ) lrw-bvar ( ie i -- ) lrw-app ( ie fn arg -- )
\   lrw-nat ( ie c-addr u -- ) a natVal's digits
\   lrw-str ( ie c-addr u -- ) a strVal's bytes
\   lrw-decl-open ( c-addr u -- ) ... lrw-decl-close ( -- )
\       a declaration {"KIND":{...}}, KIND "axiom", "def", "opaque", "thm",
\       "quot" or "inductive" (its lists' elements opened with lrw-open)
\ Members, in the record being written: lrw-member ( u c-addr u -- ),
\ lrw-text ( c-addr u key-addr key-u -- ), lrw-flag ( flag c-addr u -- ),
\ lrw-inner ( c-addr u -- ) an object member (lrw-close ends it),
\ lrw-list ( c-addr u -- ) an array member, lrw-u ( u -- ) per item,
\ lrw-list-end ( -- ); and Lean's enumerations: lrw-binder-info ( code -- )
\ (BinderInfo: 0 default, 1 implicit, 2 strictImplicit, 3 instImplicit;
\ any other code default, as the authoring writer always wrote), lrw-hints
\ ( code height -- ) (ReducibilityHints: 0 opaque, 1 abbrev, 2 regular of
\ height), lrw-safety ( code -- ) (DefinitionSafety: 0 unsafe, 1 safe,
\ 2 partial), lrw-unsafe ( flag -- ) ("isUnsafe") and lrw-quot-kind
\ ( code -- ) (QuotKind: 0 type, 1 ctor, 2 lift, 3 ind), lrw-group ( code -- )
\ (LeanForth's own mark of a declaration for Lean's relaxed check, ADR
\ 0023: 0 writes none, 1 alone, 2 more, 3 last). A hints, safety, group or
\ quotient code out of range is refused (invalid), never written as another.
\ Example, with a sink that types:
\   : show ( c-addr u -- outcome ) type cr 0 ;
\   ' show lrw-start  1 0 s" p" lrw-name-str  0 0 lrw-sort  lrw-outcome .
\   \ prints {"in":1,"str":{"pre":0,"str":"p"}} and {"ie":0,"sort":0}, then 0
\ State: one context record, lrw (the sink, the outcome, the expression
\ index still to write, the JSON writer and the line built, a slab freed
\ with the context), so that each checker context writes its own lines; one
\ run at a time in a context.

base @ decimal   \ the numbers below are decimal; the BASE kept here returns at the end
require ../lib/lib.fs
require ../lib/json-write.fs
require ../lib/slab.fs

\ Objects and arrays open at once: {"inductive":{"recs":[{"rules":[{...}]}]}}.
6 constant lrw-depth
128 constant lrw-key-room  \ the open objects' last keys, for the sorted mode

begin-structure /lrw
  field: lrw-sink            \ xt ( c-addr u -- outcome )
  field: lrw-status          \ ok, or the first refusal
  /slab +field lrw-line      \ the line built so far, its bytes
  field: lrw-pending         \ the expression index still to write, or -1
  lrw-depth lrw-key-room jw-size +field lrw-writer
end-structure
/lrw context-record: lrw
macro: lrw-w ( -- writer ) lrw lrw-writer ;macro
\ Lean's key order and string escapes (review S7); the line buffer.
: lrw-setup ( -- )
  lrw-depth lrw-key-room lrw-w jw-init drop 1 max-n lrw lrw-line slab-init drop
  true lrw-w jw-sorted ! true lrw-w jw-lean ! ;
' lrw-setup context-setup
: lrw-free ( -- ) lrw lrw-line slab-free ;
' lrw-free context-teardown

\ ---- The run and its outcome: the first refusal stays.
: lrw-start ( sink -- ) lrw lrw-sink ! outcome-ok lrw lrw-status ! ;
: lrw-outcome ( -- outcome ) lrw lrw-status @ ;
: lrw-ok? ( -- flag ) lrw-outcome ok? ;
: lrw-refuse ( outcome -- ) lrw lrw-status outcome-first! ;

\ ---- A line: one JSON text into the line buffer, which grows, then to the
\ sink, unless something was refused.
\ Room for u bytes more, asked of the heap only when the line is short of it.
macro: lrw-room ( u -- outcome )
  lrw lrw-line 2dup dup slab-capacity swap slab-count - u>
  if slab-room else 2drop outcome-ok then ;macro
: lrw-append ( c-addr u -- )
  dup lrw-room dup ok? 0= if lrw-refuse 2drop exit then drop
  tuck lrw lrw-line slab-top swap move lrw lrw-line slab-commit ;
: lrw-begin ( -- ) lrw lrw-line slab-clear ['] lrw-append lrw-w jw-start ;
: lrw-sent ( -- outcome ) lrw lrw-line slab-data lrw lrw-sink @ execute ;
: lrw-emit ( -- ) lrw-w jw-end lrw-refuse lrw-ok? if lrw-sent lrw-refuse then ;

\ ---- JSON values and members.
: lrw-open ( -- ) lrw-w jw-open-object ;
: lrw-close ( -- ) lrw-w jw-close-object ;
macro: lrw-key ( c-addr u -- ) lrw-w jw-key ;macro
: lrw-u ( u -- ) lrw-w jw-u ;
: lrw-string ( c-addr u -- ) lrw-w jw-string ;
: lrw-member ( u c-addr u -- ) lrw-key lrw-u ;
: lrw-inner ( c-addr u -- ) lrw-key lrw-open ;
: lrw-text ( c-addr u key-addr key-u -- ) lrw-key lrw-string ;
: lrw-flag ( flag c-addr u -- ) lrw-key lrw-w jw-bool ;
: lrw-list ( c-addr u -- ) lrw-key lrw-w jw-open-array ;
: lrw-list-end ( -- ) lrw-w jw-close-array ;
: lrw-record ( u c-addr u -- ) lrw-begin lrw-open lrw-member ;
: lrw-end ( -- ) lrw-close lrw-emit ;

\ ---- The metadata: LeanForth's words wrote the records, in format 3.1.0,
\ by the rules of the pinned Lean.
: lrw-version ( c-addr u -- ) s" version" lrw-text ;
: lrw-exporter ( -- )
  s" exporter" lrw-inner s" leanforth" s" name" lrw-text s" 0.1.0-dev" lrw-version
  lrw-close ;
: lrw-lean ( -- )
  s" lean" lrw-inner s" none" s" githash" lrw-text s" 4.35.0" lrw-version lrw-close ;
: lrw-meta ( -- )
  lrw-begin lrw-open s" meta" lrw-inner lrw-exporter
  s" format" lrw-inner s" 3.1.0" lrw-version lrw-close lrw-lean lrw-close lrw-end ;

\ ---- Names: {"in":IN,"str":{"pre":P,"str":"text"}} or {"in":IN,"num":{"i":I,"pre":P}}.
: lrw-name-str ( in pre c-addr u -- )
  2>r swap s" in" lrw-record s" str" lrw-inner s" pre" lrw-member 2r> s" str" lrw-text
  lrw-close lrw-end ;
: lrw-name-num ( in pre i -- )
  rot s" in" lrw-record s" num" lrw-inner s" i" lrw-member s" pre" lrw-member lrw-close
  lrw-end ;

\ ---- Levels: {"il":N,"succ":L}, "max":[A,B], "imax":[A,B] or "param":NAME.
: lrw-level ( il x c-addr u -- ) 2>r swap s" il" lrw-record 2r> lrw-member lrw-end ;
: lrw-succ ( il l -- ) s" succ" lrw-level ;
: lrw-param ( il name -- ) s" param" lrw-level ;
: lrw-pair ( il l1 l2 c-addr u -- )
  2>r rot s" il" lrw-record 2r> lrw-list swap lrw-u lrw-u lrw-list-end lrw-end ;
: lrw-max ( il l1 l2 -- ) s" max" lrw-pair ;
: lrw-imax ( il l1 l2 -- ) s" imax" lrw-pair ;

\ ---- Expressions: {"ie":N, then the node's member}, or the node's member
\ first when its key sorts before "ie".
: lrw-ie ( -- )
  lrw lrw-pending @ dup 0< if drop exit then s" ie" lrw-member -1 lrw lrw-pending ! ;
: lrw-before-ie? ( c-addr u -- flag ) s" ie" compare 0< ;
: lrw-expr ( ie c-addr u -- )
  rot lrw lrw-pending ! lrw-begin lrw-open 2dup lrw-before-ie? 0= if lrw-ie then lrw-key ;
: lrw-expr-end ( -- ) lrw-ie lrw-end ;
: lrw-expr-open ( ie c-addr u -- ) lrw-expr lrw-open ;
: lrw-expr-close ( -- ) lrw-close lrw-expr-end ;
: lrw-sort ( ie l -- ) swap s" sort" lrw-expr lrw-u lrw-expr-end ;
: lrw-bvar ( ie i -- ) swap s" bvar" lrw-expr lrw-u lrw-expr-end ;
: lrw-app ( ie fn arg -- )
  rot s" app" lrw-expr-open s" arg" lrw-member s" fn" lrw-member lrw-expr-close ;
: lrw-nat ( ie c-addr u -- ) rot s" natVal" lrw-expr lrw-string lrw-expr-end ;
: lrw-str ( ie c-addr u -- ) rot s" strVal" lrw-expr lrw-string lrw-expr-end ;

\ ---- Lean's enumerations, as the exporter spells them. A code out of
\ range refuses the run (invalid): its line is never sent.
: lrw-invalid ( -- c-addr u ) outcome-invalid lrw-refuse s" " ;
: lrw-info ( code -- c-addr u )
  case 1 of s" implicit" endof 2 of s" strictImplicit" endof
    3 of s" instImplicit" endof drop s" default" 0 endcase ;
: lrw-binder-info ( code -- ) lrw-info s" binderInfo" lrw-text ;
: lrw-safety-word ( code -- c-addr u )
  case 0 of s" unsafe" endof 1 of s" safe" endof 2 of s" partial" endof
    drop lrw-invalid 0 endcase ;
: lrw-safety ( code -- ) lrw-safety-word s" safety" lrw-text ;
: lrw-hint-word ( code -- c-addr u )
  case 0 of s" opaque" endof 1 of s" abbrev" endof drop lrw-invalid 0 endcase ;
: lrw-regular ( height -- ) lrw-open s" regular" lrw-member lrw-close ;
\ "hints": "opaque", "abbrev" or {"regular":height}.
: lrw-hints ( code height -- )
  s" hints" lrw-key over 2 = if nip lrw-regular else drop lrw-hint-word lrw-string then ;
: lrw-unsafe ( flag -- ) s" isUnsafe" lrw-flag ;
\ "group" (ADR 0023): nothing for 0, else alone 1, more 2, last 3.
: lrw-group-word ( code -- c-addr u )
  case 1 of s" alone" endof 2 of s" more" endof 3 of s" last" endof
    drop lrw-invalid 0 endcase ;
: lrw-group ( code -- ) ?dup if lrw-group-word s" group" lrw-text then ;
\ "kind": a quotient's QuotKind (0 type, 1 ctor, 2 lift, 3 ind).
: lrw-quot-word ( code -- c-addr u )
  case 0 of s" type" endof 1 of s" ctor" endof 2 of s" lift" endof 3 of s" ind" endof
    drop lrw-invalid 0 endcase ;
: lrw-quot-kind ( code -- ) lrw-quot-word s" kind" lrw-text ;

\ ---- Declarations: {"KIND":{members in key order}}.
: lrw-decl-open ( c-addr u -- ) lrw-begin lrw-open lrw-inner ;
: lrw-decl-close ( -- ) lrw-close lrw-end ;

base !   \ the BASE this file was loaded with
