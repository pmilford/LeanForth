\ A question of Lean's code to the kernel: Lean.Kernel.check (kernel/type_checker.cpp's
\ lean_kernel_check), the type of a term over an Environment and a local context, with the
\ whole term checked (docs/development/BRIDGE.md, "Questions to the kernel"; ADR 0012
\ Amendment 4). Untrusted: the answer is for Lean's elaborator.
\
\ kernel-check ( env lctx e -- r )  every argument consumed (as the seeds' records say); r
\     is Except.ok of the type, or Except.error of a Kernel.Exception: Lean's own when Lean
\     refuses the term, else `other "LeanForth: Lean.Kernel.check has no answer: ..."`,
\     noted for elab's report (rt/io.fs's io-asked-noted), which then gives status 2.
\ kernel-bare? ( -- flag )  since kernel-bare-clear ( -- ) an answer was given that is equal
\     to Lean's but not the same: a binder's name and info, or an mdata, is missing in it
\
\ How. The term is closed over the free variables that it reaches (through their types and
\ values), fun for a local and let for a let variable (lctx.fs), and written as the value of
\ a theorem whose type is Prop: one step of the session, which session.fs's judge-slot ends
\ rejected whatever is found. The step's check audits the closed term, enters its binders
\ without a check of them, as Lean has them in its context, infers the type of the rest and
\ reads it back (read-back.fs) into a cell. The caller reads the cell, never the outcome.
\
\ A question asked while a declaration is added or checked is refused before anything is
\ touched: there is one context record a call (kd, lx, aq), and one step at a time.
\
\ Example (the seeds of Lean loaded and bound):
\   env lctx e kernel-check  dup obj-tag if 0 ctor-get use-type else its-exception then
\
\ State: one context record, aq; the notes are rt/io.fs's; kd is add-decl.fs's.

base @ decimal
require ./add-decl.fs
require ./lctx.fs
require ./read-back.fs
require ../rt/io.fs

bridge-open
import: local-decl-find Lean.LocalContext.find? ( lctx fvar-id -- option )
lf-bridge-private set-current
begin-structure /aq
  field: aq-lctx            \ the question's local context and term (owned)
  field: aq-term
  /memo +field aq-met       \ the names of the free variables met
  field: aq-lost            \ true: the term has one that the context lacks
  field: aq-params          \ every universe parameter met, once, a List (owned)
  field: aq-outcome         \ how the check ended
  field: aq-type            \ the type found, an Expr (owned), or 0
end-structure
/aq context-record: aq
1 cells context-record: bare    \ kernel-bare?
: asked-free ( -- )
  lx-free  aq aq-met nmap-free  aq aq-lctx held-go  aq aq-term held-go
  aq aq-params held-go  aq aq-type held-go ;
' asked-free context-teardown
lf-bridge set-current
: kernel-bare? ( -- flag ) bare @ ;
: kernel-bare-clear ( -- ) false bare ! ;
lf-bridge-private set-current

\ ---- The answers without a type. Lean's own exceptions, and LeanForth's, which is noted.
: unanswered ( s -- r ) {: s :}
  asked-check io-asked-noted
  s" LeanForth: Lean.Kernel.check has no answer: " msg-new s string-text msg+ s dec
  text-exc except-error ;
: no-answer ( c-addr u -- r ) msg-new unanswered ;
: lean-refuses ( exc -- r ) except-error ;

\ ---- The locals the term reaches, each after those its type and value use.
: decl-type ( ldecl -- e ) 3 ctor-get ;
: decl-value ( ldecl -- e | 0 ) dup obj-tag if 4 ctor-get else drop 0 then ;
defer reach-locals ( e -- )
: local-new ( fvar ldecl -- ) {: x d :}
  d decl-type reach-locals  d decl-value ?dup if reach-locals then
  d 2 ctor-get d decl-type  d decl-value ?dup if x known-let+ else 0 x known-local+ then ;
\ (The declaration is borrowed: aq-lctx holds it.)
: met-new ( fvar -- )
  dup fvar-name {: x n :}
  0 box n aq aq-met nmap!
  aq aq-lctx @ counted n counted local-decl-find option-held
  ?dup if x swap local-new else true aq aq-lost ! then ;
: met-once ( fvar -- )
  dup fvar-name aq aq-met nmap-entry if drop else met-new then ;
: reach-step ( e w -- flag )
  drop dup has-fvar? 0= if drop false exit then
  dup expr-kind k-fvar = if met-once false else drop true then ;
:noname ( e -- ) ['] reach-step walked drop ; is reach-locals

\ ---- Every universe parameter that occurs, once: Lean asks for no list of them here
\ (its check without names), LeanForth's kernel wants each declared.
: param+ ( name -- )
  dup aq aq-params @ member? if drop exit then
  counted aq aq-params @ list-cons aq aq-params ! ;
: level-params+ ( l -- )
  dup level-has-param? 0= if drop exit then
  dup level-kind l-param = if level-arg param+ exit then
  dup level-kind l-succ <> if dup level-rhs recurse then level-arg recurse ;
: params-step ( e w -- flag )
  drop dup has-level-param? 0= if drop false exit then
  dup expr-kind k-sort = if dup sort-level level-params+ then
  dup expr-kind k-const = if dup const-levels ['] level-params+ list-each then
  drop true ;
: params-found ( e -- ) ['] params-step walked drop ;

\ ---- Before the kernel: what Lean refuses without it, and what LeanForth cannot ask.
: whole ( -- e )   \ the term under the binders of the locals (borrowed)
  aq aq-term @ 0 locals# ['] expr-mk-lambda close ;
: hidden? ( -- flag ) kd kd-kenv @ parts-hidden? exported-view @ 0= and ;
: mvar-text ( -- c-addr u ) s" kernel type checker does not support meta variables" ;
: term-refused ( e -- r | 0 )
  dup has-expr-mvar? if drop mvar-text kexc-text lean-refuses exit then
  dup has-loose-bvars? if drop loose-exc lean-refuses exit then
  reach-locals aq aq-lost @ dup if
    drop s" unknown free variable" kexc-text lean-refuses then ;
\ Lean's refusal, or LeanForth's when the constant is missing because LeanForth gave no
\ verdict on its declaration (add-decl.fs's missing-noted).
: missing-refused ( exc -- r )
  kd kd-detail @ ?dup 0= if lean-refuses exit then
  0 kd kd-detail !  swap dec unanswered ;
\ (The term's constants are Lean's to refuse; its locals' types Lean never checks.)
: const-refused ( e -- r | 0 )
  dup params-found  aq aq-params @ kd kd-params !
  aq aq-term @ scan ?dup if nip missing-refused exit then
  scan dup if dec s" the type of a local variable uses a constant that it cannot"
    no-answer then ;
: gap-refused ( e -- r | 0 )
  dup has-mvar? swap has-fvar? or dup if
    drop s" a metavariable or a loose variable is left in it or its context" no-answer
  then ;
\ The imported constants it needs, checked as a declaration's are.
: need-refused ( e -- r | 0 )
  ks-need cl-ok? if 0 exit then need drop cl-again unanswered ;
: enter-refused ( -- r | 0 )
  kd kd-kenv @ ks-enter dup ok? if drop 0 exit then
  s" the kernel session did not open: " msg-new swap outcome-text msg+ unanswered ;

\ ---- In the check: the closed term audited, its binders entered, the rest's type found.
: lam-entered ( node -- body outcome )
  dup lf-term-first@ lf-minfer-enter-binder swap lf-term-second@ swap ;
: let-entered ( node -- body outcome )
  dup lf-let-type lf-minfer-close ok-then? if over lf-let-value lf-minfer-let-bound then
  swap lf-let-body swap ;
: next-entered ( node k x -- body outcome )
  2drop dup lf-let? if let-entered else lam-entered then ;
: type-found ( -- type outcome )
  lf-check-left @ lf-minfer-start-env
  lf-check-value-root locals# 0 ['] next-entered ok-fold ok-then?
  if lf-minfer-walk else no-result then ;
: locals-array ( -- a ) lx lx-fvars @ ;
\ Only what reads the type back may fail by itself: a THROW of a kernel word goes on.
: type-read ( type -- outcome )
  locals-array ['] read-back catch if 2drop outcome-unsupported exit then
  aq aq-type ! outcome-ok ;
: inferred ( -- outcome ) type-found ok-then? if type-read then ;
: question ( -- )
  lf-check-begin ['] lf-check-audit ok-and ['] inferred ok-and
  lf-check-over aq aq-outcome ! ;

\ ---- The step, and its answer. The theorem's name is a number no Lean file can write, and
\ its type is Prop, which no theorem has.
: question-name ( -- name ) 0 box 1 box name-mk-num ;
: question-type ( -- e ) 0 box expr-mk-sort ;
: question-cinfo ( e -- cinfo )
  question-name aq aq-params @ counted question-type cval-new
  swap counted 0 box thm-new dup kind-thm cinfo-new swap dec ;
: mdata-step ( e w -- flag )
  swap expr-kind k-mdata = if 1 swap walk-n ! false else drop true then ;
: mdata-in? ( e -- flag ) ['] mdata-step walked 0<> ;
: type-given ( e -- r )
  mdata-in? read-binders? or if true bare ! then  aq aq-type @ counted except-ok ;
: kernel-refused ( -- r )
  ks-code rule-msg text-exc lean-refuses ;
: no-verdict-text ( -- s )
  ks-broken? if s" the kernel session has stopped" msg-new exit then
  s" its check ended without one: " msg-new aq aq-outcome @ outcome-text msg+ ;
: given ( e -- r )
  aq aq-outcome @ dup ok? if drop type-given exit then nip
  outcome-rejected = ks-code ruled? and
  if kernel-refused else no-verdict-text unanswered then ;
: step-taken ( e -- r )
  dup question-cinfo dup default-fuel ['] question ks-ask dec given ;
\ Why the closed term cannot be asked, or 0 and the session is entered.
: whole-refused ( e -- r | 0 )
  dup const-refused ?dup if nip exit then
  dup gap-refused ?dup if nip exit then
  enter-refused ?dup if nip exit then  need-refused ;
: reply ( -- r )
  hidden? if s" the imports were read without their hidden parts" no-answer exit then
  aq aq-term @ term-refused ?dup if exit then
  whole dup whole-refused ?dup if nip exit then  step-taken ;

\ ---- The call.
: aq-start ( lctx e -- )
  asked-free aq /aq erase  lx-start
  aq aq-term !  aq aq-lctx !  0 box aq aq-params !  outcome-unknown aq aq-outcome ! ;
: too-deep ( -- r )
  closure-stopped s" it recursed too deep" no-answer ;
\ What a question leaves: the session as before, but for the checked imports. One that it
\ opened over an Environment without the quotient has too small a base for the file.
: let-go-of ( opened? -- )
  give-back asked-free kd kd-detail held-go
  if ks-own-base? ks-broken? 0= and if ks-close then then ;
: guarded-asked ( -- r )
  kss-open? 0= {: new? :}
  ['] reply ['] ks-apart catch dup if dup deep? if 2drop too-deep 0 then then
  new? let-go-of throw ;
: busy-answer ( kenv lctx e -- r )
  dec dec dec s" the kernel is at work on a declaration" no-answer ;
lf-rt set-current
: kernel-check ( env lctx e -- r )
  rot to-kernel-env -rot ks-busy? if busy-answer exit then
  aq-start 0 box default-fuel call-start ['] guarded-asked during-own ;
bridge-close
base !
