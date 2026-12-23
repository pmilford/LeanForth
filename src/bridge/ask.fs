\ The questions of Lean's code to the kernel about a term that is no declaration
\ (kernel/type_checker.cpp, library/elab_environment.cpp's lean_kernel_check,
\ lean_kernel_whnf and lean_kernel_is_def_eq), over an Environment and a local context
\ (docs/development/BRIDGE.md, "Questions to the kernel"; ADR 0012 Amendment 4).
\ Untrusted: the answers are for Lean's elaborator.
\
\ kernel-check ( env lctx e -- r )       Lean.Kernel.check: e's type, all of e checked
\ kernel-whnf ( env lctx e -- r )        Lean.Kernel.whnf: e's weak head normal form
\ kernel-is-def-eq ( env lctx a b -- r ) Lean.Kernel.isDefEq: a Bool
\     Every argument consumed (as the seeds' records say); r is Except.ok of the answer,
\     or Except.error of a Kernel.Exception: Lean's own when Lean.Kernel.check refuses e,
\     else `other "LeanForth: Lean.Kernel.X has no answer: ..."`, noted for elab's report
\     (rt/io.fs's io-asked-noted), which then gives status 2. Lean's kernel can answer
\     whnf and isDefEq of a term that check refuses; LeanForth says that it has no answer.
\ kernel-bare-each ( xt -- )  xt ( c-addr u -- ) on the Lean name of each function that
\     has, since kernel-bare-clear ( -- ), given an answer equal to Lean's but not the
\     same: a binder's name and info, or an mdata, is missing in it
\
\ How. The term is closed over the free variables that it reaches (through their types and
\ values), fun for a local and let for a let variable (lctx.fs), and written as the value
\ of a theorem whose type is Prop: one step of the session, which session.fs's judge-slot
\ ends rejected whatever is found. The step's check audits the closed term, enters its
\ binders without a check of them, as Lean has them in its context, does the question's
\ job on the rest and leaves the answer, read back (read-back.fs), in a cell. The caller
\ reads the cell and how the check ended, never the slot's outcome. The two terms of
\ isDefEq go as one application, whose type nobody asks.
\
\ A question asked while a declaration is added or checked is refused before anything is
\ touched: there is one context record a call (kd, lx, aq), and one step at a time.
\
\ Example (the seeds of Lean loaded and bound):
\   env lctx e kernel-check  dup obj-tag if 0 ctor-get use-type else its-exception then
\
\ State: two context records, aq and bare; the notes are rt/io.fs's; kd is add-decl.fs's.

base @ decimal
require ./add-decl.fs
require ./lctx.fs
require ./read-back.fs
require ../rt/io.fs

bridge-open
import: local-decl-find Lean.LocalContext.find? ( lctx fvar-id -- option )
lf-bridge-private set-current
begin-structure /aq
  field: aq-ask             \ which question: asked-check, asked-whnf or asked-def-eq
  field: aq-job             \ xt ( body -- outcome ): what it asks of the entered term
  field: aq-lctx            \ the question's local context and term (owned)
  field: aq-term
  /memo +field aq-met       \ the names of the free variables met
  field: aq-lost            \ true: the term has one that the context lacks
  field: aq-params          \ every universe parameter met, once, a List (owned)
  field: aq-outcome         \ how the check ended
  field: aq-answer          \ the answer found, an Expr (owned) or a boxed flag, or 0
end-structure
/aq context-record: aq
1 cells context-record: bare    \ a bit for each function (kernel-bare-each)
: asked-free ( -- )
  lx-free  aq aq-met nmap-free  aq aq-lctx held-go  aq aq-term held-go
  aq aq-params held-go  aq aq-answer held-go ;
' asked-free context-teardown
lf-bridge set-current
: kernel-bare-clear ( -- ) 0 bare ! ;
: bare-one ( xt ask -- xt )
  dup bare @ swap mask-bit? if io-asked-name 2 pick execute else drop then ;
: kernel-bare-each ( xt -- ) asked-check bare-one asked-whnf bare-one drop ;
lf-bridge-private set-current
: bare-noted ( -- ) 1 aq aq-ask @ lshift bare @ or bare ! ;

\ ---- The answers without a result. Lean's own exceptions, and LeanForth's, which is
\ noted.
: unanswered-of ( s ask -- r ) {: s ask :}
  ask io-asked-noted
  s" LeanForth: " msg-new ask io-asked-name msg+ s"  has no answer: " msg+
  s string-text msg+ s dec  text-exc except-error ;
: unanswered ( s -- r ) aq aq-ask @ unanswered-of ;
: no-answer ( c-addr u -- r ) msg-new unanswered ;
\ (The exceptions made here are check's; Lean may answer the others all the same.)
: lean-refuses ( exc -- r )
  aq aq-ask @ asked-check = if except-error exit then
  dec s" Lean.Kernel.check refuses the term" no-answer ;

\ ---- The locals the term reaches, each after those its type and value use.
: ldecl-type ( ldecl -- e ) 3 ctor-get ;
: ldecl-value ( ldecl -- e | 0 ) dup obj-tag if 4 ctor-get else drop 0 then ;
defer reach-locals ( e -- )
: local-new ( fvar ldecl -- ) {: x d :}
  d ldecl-type reach-locals  d ldecl-value ?dup if reach-locals then
  d 2 ctor-get d ldecl-type
  d ldecl-value ?dup if x known-let+ else 0 x known-local+ then ;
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
: closed-term ( -- e )   \ the term under the binders of the locals (borrowed)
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

\ ---- In the check: the closed term audited, its binders entered, the job done on the
\ rest.
: lam-entered ( node -- body outcome )
  dup lf-term-first@ lf-minfer-enter-binder swap lf-term-second@ swap ;
: let-entered ( node -- body outcome )
  dup lf-let-type lf-minfer-close ok-then? if over lf-let-value lf-minfer-let-bound then
  swap lf-let-body swap ;
: next-entered ( node k x -- body outcome )
  2drop dup lf-let? if let-entered else lam-entered then ;
: binders-entered ( -- body outcome )
  lf-check-left @ lf-minfer-start-env
  lf-check-value-root locals# 0 ['] next-entered ok-fold ;
: locals-array ( -- a ) lx lx-fvars @ ;
\ Only what reads the answer back may fail by itself: a THROW of a kernel word goes on.
: answer-read ( term -- outcome )
  locals-array ['] read-back catch if 2drop outcome-unsupported exit then
  aq aq-answer ! outcome-ok ;
\ The jobs. whnf and isDefEq want the term with free variables in it, as Lean has it.
: check-job ( body -- outcome ) lf-minfer-walk ok-then? if answer-read then ;
: whnf-job ( body -- outcome )
  lf-minfer-close ok-then? if lf-minfer-whnf-job ok-then? if answer-read then then ;
: flag-answer ( flag -- outcome ) 1 and box aq aq-answer ! outcome-ok ;
\ A no is an answer only when the kernel decided it; else the comparison met a limit.
: flag-decided ( outcome -- outcome' )
  dup ok? if drop true flag-answer exit then
  dup lf-minfer-no? if drop false flag-answer then ;
: def-eq-job ( body -- outcome )
  lf-minfer-close ok-then? if
    dup lf-term-first@ swap lf-term-second@ lf-minfer-compare flag-decided then ;
: asked-of-rest ( -- outcome ) binders-entered ok-then? if aq aq-job @ execute then ;
: question ( -- )
  lf-check-begin ['] lf-check-audit ok-and ['] asked-of-rest ok-and
  lf-check-over aq aq-outcome ! ;

\ ---- The step, and its answer. The theorem's name is a number no Lean file can write,
\ and its type is Prop, which no theorem has.
: question-name ( -- name ) 0 box 1 box name-mk-num ;
: question-type ( -- e ) 0 box expr-mk-sort ;
: question-cinfo ( e -- cinfo )
  question-name aq aq-params @ counted question-type cval-new
  swap counted 0 box thm-new dup kind-thm cinfo-new swap dec ;
: mdata-step ( e w -- flag )
  swap expr-kind k-mdata = if 1 swap walk-n ! false else drop true then ;
: mdata-in? ( e -- flag ) ['] mdata-step walked 0<> ;
\ (A flag has no names to miss.)
: bare-answer? ( e -- flag )
  aq aq-answer @ object? if mdata-in? read-binders? or else drop false then ;
: answer-given ( e -- r )
  bare-answer? if bare-noted then  aq aq-answer @ counted except-ok ;
: kernel-refused ( -- r )
  ks-code rule-msg text-exc lean-refuses ;
: no-verdict-text ( -- s )
  ks-broken? if s" the kernel session has stopped" msg-new exit then
  s" its check ended without one: " msg-new aq aq-outcome @ outcome-text msg+ ;
: given ( e -- r )
  aq aq-outcome @ dup ok? if drop answer-given exit then nip
  outcome-rejected = ks-code ruled? and
  if kernel-refused else no-verdict-text unanswered then ;
: step-taken ( e -- r )
  dup question-cinfo dup default-fuel ['] question ks-ask dec given ;
\ Why the closed term cannot be asked, or 0 and the session is entered.
: closed-refused ( e -- r | 0 )
  dup const-refused ?dup if nip exit then
  dup gap-refused ?dup if nip exit then
  enter-refused ?dup if nip exit then  need-refused ;
: reply ( -- r )
  hidden? if s" the imports were read without their hidden parts" no-answer exit then
  aq aq-term @ term-refused ?dup if exit then
  closed-term dup closed-refused ?dup if nip exit then  step-taken ;

\ ---- The call.
: aq-start ( lctx e job ask -- )
  asked-free aq /aq erase  lx-start
  aq aq-ask !  aq aq-job !  aq aq-term !  aq aq-lctx !
  0 box aq aq-params !  outcome-unknown aq aq-outcome ! ;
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
: busy-answer ( kenv lctx e job ask -- r )   \ (aq is the running question's)
  nip >r dec dec dec s" the kernel is at work on a declaration" msg-new r> unanswered-of ;
: answered ( env lctx e job ask -- r ) {: env lctx e job ask :}
  env to-kernel-env lctx e job ask  ks-busy? if busy-answer exit then
  aq-start 0 box default-fuel call-start ['] guarded-asked during-own ;
lf-rt set-current
: kernel-check ( env lctx e -- r ) ['] check-job asked-check answered ;
: kernel-whnf ( env lctx e -- r ) ['] whnf-job asked-whnf answered ;
: kernel-is-def-eq ( env lctx a b -- r )
  expr-mk-app ['] def-eq-job asked-def-eq answered ;
bridge-close
base !
