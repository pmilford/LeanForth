\ Names, levels and expressions given to a stage by a program, piece by piece, and not as
\ the lines of an export (ADR 0030). Each word fills the reader's own record
\ (import/ndjson.fs) and hands it over as the reader does: the handlers, their checks,
\ their limits and the counting are those of the text, and only the text is left out. What
\ the text's reader asks of a reference is asked here by the same words (ref-in, name+),
\ and that a text is UTF-8, which its writer asks, by utf8-valid?. [import] code: it is
\ untrusted and fails closed, but a wrong piece is a different claim, so
\ tests/bridge/two-ways.fs compares what both ways put into a stage byte for byte.
\ LeanForth-specific.
\
\ The words of a kind, all ( ... stage -- outcome ), for use inside a read of the stage
\ (stage-produce, stage-step) after its metadata line. in, il and ie are the piece's own
\ number, given as in an export (names and levels from 1, 0 being the anonymous name and
\ level zero; expressions from 0); every other number is of a piece given before.
\   piece-name-str ( in pre c-addr u stage -- outcome )
\   piece-name-num ( in pre u stage -- outcome )
\   piece-succ ( il l stage -- outcome )      piece-param ( il name stage -- outcome )
\   piece-max ( il l1 l2 stage -- outcome )   piece-imax ( il l1 l2 stage -- outcome )
\   piece-bvar ( ie u stage -- outcome )      piece-sort ( ie l stage -- outcome )
\   piece-app ( ie fn arg stage -- outcome )
\   piece-lam ( ie info name type body stage -- outcome )   piece-forall: the same
\   piece-let ( ie name type value body stage -- outcome )  its nondep flag is false
\   piece-proj ( ie name idx struct stage -- outcome )
\   piece-nat ( ie c-addr u stage -- outcome )  the digits in their one proper form, which
\                 is not asked again (the caller writes them with nat>decimal)
\   piece-str ( ie c-addr u stage -- outcome )
\   A constant: piece-list ( stage -- outcome ), piece-item ( l stage -- outcome ) for
\   each of its levels, then piece-const ( ie name stage -- outcome ). The stage makes one
\   list at a time, so every piece of the levels is given before piece-list.
\ Outcomes: the handler's (full, invalid, unsupported); invalid with "bad reference" for a
\ number not given yet, or the anonymous name where a name must be; invalid for a text
\ that is not UTF-8, and for an info that is no binder kind (0 to 3); invalid before the
\ metadata, or from a handler, whose record is then left as it is. The first refusal ends
\ the read: the caller gives no piece after it.
\ Example, in a stage-produce ( stage in s ): Prop is expression 0, then fun x : Prop => x
\   1 0 s" x" s @ piece-name-str drop   0 0 s @ piece-sort drop
\   1 0 s @ piece-bvar drop   2 0 1 0 1 s @ piece-lam .   \ 0, ok
base @ decimal
require ../lib/lib.fs
require ../lib/outcome.fs
require ../lib/bytes.fs
require ../lib/decimal.fs
require ../lib/pools.fs
require ./ndjson.fs
require ./stage-records.fs

\ A member of the record: i, looked up in the map, into the slot, unless refused before.
: member-in ( outcome i slot map export -- outcome' )
  {: slot map x :}  over ok? 0= if drop exit then  nip
  map x ref-in ok-then? if slot ! outcome-ok then ;
: name-in ( outcome i slot export -- outcome' ) dup export-name-map swap member-in ;
: level-in ( outcome i slot export -- outcome' ) dup export-level-map swap member-in ;
: expr-in ( outcome i slot export -- outcome' ) dup export-expr-map swap member-in ;
: name+-in ( outcome i slot export -- outcome' )   \ not the anonymous name
  {: slot x :}  over ok? 0= if drop exit then  nip
  x swap x export-name-map x ref-in name+ ok-then? if slot ! outcome-ok then ;
\ The record handed over under its number, unless refused before.
: piece-given ( outcome i family export -- outcome' )
  3 pick ok? if record-given nip else 2drop drop then ;
: utf8-outcome ( c-addr u -- outcome ) utf8-valid? flag>outcome ;
\ What is no reference, into the slot, unless refused before: the record of a handler that
\ runs stays as it is. A cell, two, and a binder kind: one from 4 on would make another
\ kind of term of the binder (core/compact-exprs.fs adds it to the tag).
: slot-in ( outcome x slot -- outcome ) {: o x slot :}  o ok? if x slot ! then  o ;
: pair-in ( outcome x1 x2 slot -- outcome )
  {: o x1 x2 slot :}  o ok? if x1 x2 slot 2! then  o ;
4 constant binder-kinds
: info-in ( outcome info slot -- outcome' )
  {: o info slot :}  o ok? 0= if o exit then
  info binder-kinds u< 0= if outcome-invalid exit then  info slot !  outcome-ok ;

\ ---- Names.
: piece-name-str ( in pre c-addr u stage -- outcome )
  stage-export dup export-record {: in pre a u x r :}
  a u utf8-outcome dup ok? 0= if exit then drop
  kind-name-str x record-begin  a u r name-part pair-in
  pre r name-prefix x name-in  in name-family x piece-given ;
: piece-name-num ( in pre u stage -- outcome )
  stage-export dup export-record {: in pre u x r :}
  kind-name-num x record-begin  u u>decimal r name-part pair-in
  pre r name-prefix x name-in  in name-family x piece-given ;

\ ---- Levels.
: piece-succ ( il l stage -- outcome )
  stage-export {: il l x :}  kind-succ x record-begin
  l x export-record succ-of x level-in  il level-family x piece-given ;
: piece-param ( il name stage -- outcome )
  stage-export {: il n x :}  kind-param x record-begin
  n x export-record param-name x name+-in  il level-family x piece-given ;
: piece-pair ( il l1 l2 stage kind -- outcome )
  swap stage-export dup export-record {: il a b kind x r :}  kind x record-begin
  a r max-left x level-in  b r max-right x level-in  il level-family x piece-given ;
: piece-max ( il l1 l2 stage -- outcome ) kind-max piece-pair ;
: piece-imax ( il l1 l2 stage -- outcome ) kind-imax piece-pair ;

\ ---- Expressions.
: piece-bvar ( ie u stage -- outcome )
  stage-export {: ie u x :}  kind-bvar x record-begin
  u x export-record bvar-index slot-in  ie expr-family x piece-given ;
: piece-sort ( ie l stage -- outcome )
  stage-export {: ie l x :}  kind-sort x record-begin
  l x export-record sort-level x level-in  ie expr-family x piece-given ;
: piece-app ( ie fn arg stage -- outcome )
  stage-export dup export-record {: ie f a x r :}  kind-app x record-begin
  f r app-fn x expr-in  a r app-arg x expr-in  ie expr-family x piece-given ;
: piece-binder ( ie info name type body stage kind -- outcome )
  swap stage-export dup export-record {: ie info n t b kind x r :}
  kind x record-begin  info r binder-info info-in  n r binder-name x name-in
  t r binder-type x expr-in  b r binder-body x expr-in  ie expr-family x piece-given ;
: piece-lam ( ie info name type body stage -- outcome ) kind-lam piece-binder ;
: piece-forall ( ie info name type body stage -- outcome ) kind-forall piece-binder ;
: piece-let ( ie name type value body stage -- outcome )
  stage-export dup export-record {: ie n t v b x r :}
  kind-let x record-begin  false r let-nondep slot-in
  n r let-name x name-in  t r let-type x expr-in
  v r let-value x expr-in  b r let-body x expr-in  ie expr-family x piece-given ;
: piece-proj ( ie name idx struct stage -- outcome )
  stage-export dup export-record {: ie n u s x r :}
  kind-proj x record-begin  u r proj-idx slot-in  n r proj-type-name x name+-in
  s r proj-struct x expr-in  ie expr-family x piece-given ;
: piece-literal ( ie c-addr u stage kind -- outcome )
  swap stage-export {: ie a u kind x :}  kind x record-begin
  a u x export-record literal-text pair-in  ie expr-family x piece-given ;
: piece-nat ( ie c-addr u stage -- outcome ) kind-natval piece-literal ;
: piece-str ( ie c-addr u stage -- outcome )
  2 pick 2 pick utf8-outcome dup ok? if drop kind-strval piece-literal exit then
  >r 2drop 2drop r> ;

\ ---- A constant, and its levels before it.
: piece-list ( stage -- outcome ) stage-tuples tuple-start ;
: piece-item ( l stage -- outcome )
  {: s :}  s stage-export dup export-level-map swap ref-in ok-then?
  if s export>level dup s stage-tier level-valid? s tuple-add? then ;
: piece-const ( ie name stage -- outcome )
  dup stage-tuples tuple-end rot stage-export {: ie n t outcome x :}
  outcome ok? 0= if outcome exit then  kind-const x record-begin
  t x export-record const-tuple slot-in  n x export-record const-name x name+-in
  ie expr-family x piece-given ;
base !
