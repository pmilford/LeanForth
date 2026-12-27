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
\     or Except.error of a Kernel.Exception. For check: Lean's own (fault.fs's when the
\     kernel refuses e), or one that can be another than Lean's (told by
\     kernel-lost-each): of two faults the audit before the kernel can find the other
\     one, and a place that fault.fs does not find gives `other` with Lean's heading;
\     else `other "LeanForth: Lean.Kernel.X has no answer: ..."`, noted for elab's report
\     (rt/io.fs's io-asked-noted), which then gives status 2. Lean's kernel can answer
\     whnf and isDefEq of every term; LeanForth has no answer for one with a metavariable,
\     an unknown or loose variable or an unknown constant, and can have one for another
\     term that check refuses.
\ It sets add-decl.fs's add-settled: the exception for a declaration that the kernel
\     refused, asked for in the same way after the refusal; and what the add cannot give
\     as Lean does is told.
\ kernel-bare-each ( xt -- )  xt ( c-addr u -- ) on the Lean name of each function that
\     has, since kernel-bare-clear ( -- ), given an answer with a binder whose name and
\     info are not known to be Lean's (guess.fs), for which Lean's == does not ask
\ kernel-lost-each ( xt -- )  the same for each that gave an answer which may lack an
\     mdata or the mark of a `have` that Lean's has, so that Lean's == can tell them apart
\     (mdata.fs), or a type with the names that Lean's cache lent it,
\     or an error that can be another than Lean's;
\     Lean.Environment.addDeclCore is a name too, for the exception of a declaration and
\     for one that nests deeper than Lean's kernel was to go, and
\     Lean.Kernel.getDiagnostics, for the counts that LeanForth's kernel does not make
\ kernel-told@ ( -- bare lost ), kernel-told! ( bare lost -- )  both as masks of bits, for
\     another process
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
\ A question changes nothing for a later declaration. It is asked over the imports of the
\ file alone (add-decl.fs's file-kenv): one over an Environment with other imports has
\ an answer only when its term needs no constant, and a constant that the file neither
\ imported nor declared is refused, before the session has it. What was met until then
\ is forgotten (closure.fs's cl-forget); an import that the kernel itself rejects stays
\ rejected, as it is for a declaration.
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
require ./mdata.fs
require ./guess.fs
require ./fault.fs
require ./nests.fs
require ../rt/io.fs
require ../rt/tasks.fs

bridge-open
import: local-decl-find Lean.LocalContext.find? ( lctx fvar-id -- option )
lf-bridge-private set-current
begin-structure /aq
  field: aq-ask             \ which question: asked-check, asked-whnf or asked-def-eq
  field: aq-job             \ xt ( body -- outcome ): what it asks of the entered term
  field: aq-lctx            \ the question's local context and term (owned)
  field: aq-term
  /memo +field aq-met       \ the names of the free variables met
  /memo +field aq-mdata     \ terms under an mdata node: the closed term's, and those of
                            \ the constants that the check looked up (mdata.fs)
  /memo +field aq-walked    \ of a declaration: the terms gone into for its depth
  field: aq-lost            \ true: the term has one that the context lacks; of an
                            \ exception found, a type in it may lack an mdata
  field: aq-astray          \ true: only a local's type or value has one
  field: aq-params          \ every universe parameter met, once, a List (owned)
  field: aq-outcome         \ how the check ended
  field: aq-answer          \ the answer found, an Expr (owned) or a boxed flag, or 0; of
                            \ a refused term Lean's exception
  field: aq-decl            \ a declaration that was refused (borrowed), and the code of
  field: aq-code            \ its refusal
end-structure
/aq context-record: aq
2 cells context-record: bare    \ a bit for each function (kernel-bare-each), and the
                                \ same for kernel-lost-each
: asked-free ( -- )
  lx-free  aq aq-met nmap-free  aq aq-mdata memo-free  aq aq-walked memo-free
  aq aq-lctx held-go  aq aq-term held-go  aq aq-params held-go  aq aq-answer held-go ;
' asked-free context-teardown
lf-bridge set-current
: kernel-bare-clear ( -- ) bare 2 cells erase ;
: kernel-told@ ( -- bare lost ) bare @ bare cell+ @ ;
: kernel-told! ( bare lost -- ) bare cell+ ! bare ! ;
lf-bridge-private set-current
: told-one ( xt mask ask -- xt mask )
  2dup mask-bit? if io-asked-name 3 pick execute else drop then ;
: told-each ( xt mask -- ) asked-check told-one asked-whnf told-one
  asked-decl told-one asked-counts told-one 2drop ;
lf-bridge set-current
: kernel-bare-each ( xt -- ) bare @ told-each ;
: kernel-lost-each ( xt -- ) bare cell+ @ told-each ;
lf-bridge-private set-current
: told! ( a-addr -- ) 1 aq aq-ask @ lshift over @ or swap ! ;
: bare-noted ( -- ) bare told! ;
: lost-noted ( -- ) bare cell+ told! ;

\ ---- The answers without a result. Lean's own exceptions, and LeanForth's, which is
\ noted.
: unanswered-of ( s ask -- r ) {: s ask :}
  ask io-asked-noted
  s" LeanForth: " msg-new ask io-asked-name msg+ s"  has no answer: " msg+
  s string-text msg+ s dec  text-exc except-error ;
: unanswered ( s -- r ) aq aq-ask @ unanswered-of ;
: no-answer ( c-addr u -- r ) msg-new unanswered ;
: of-check? ( -- flag ) aq aq-ask @ asked-check = ;
: of-whnf? ( -- flag ) aq aq-ask @ asked-whnf = ;
\ (The exceptions made here are check's; Lean may answer the others all the same.)
: lean-refuses ( exc -- r )
  of-check? if except-error exit then
  dec s" Lean.Kernel.check refuses the term" no-answer ;

\ ---- The locals the term reaches, each after those its type and value use.
: ldecl-type ( ldecl -- e ) 3 ctor-get ;
: ldecl-value ( ldecl -- e | 0 ) dup obj-tag if 4 ctor-get else drop 0 then ;
defer reach-locals ( e -- )
: reach-inner ( e -- )   \ of a local's type or value, which Lean's check never looks at
  aq aq-lost @ {: e was :}  e reach-locals
  aq aq-lost @ was <> if true aq aq-astray ! then  was aq aq-lost ! ;
: local-new ( fvar ldecl -- ) {: x d :}
  d ldecl-type reach-inner  d ldecl-value ?dup if reach-inner then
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
\ A fault that the audit found: Lean's own exception when the term is that one node; else
\ Lean can come to another fault first, and it is told.
: audit-refuses ( exc -- r )
  of-check?  aq aq-term @ one-node? 0= and if lost-noted then  lean-refuses ;
: astray-refused ( -- r | 0 )
  aq aq-astray @ dup if
    drop s" a local variable's type or value has a free variable that the context lacks"
    no-answer then ;
: locals-refused ( e -- r | 0 )
  reach-locals  aq aq-lost @ 0= if astray-refused exit then
  s" unknown free variable" kexc-text audit-refuses ;
: term-refused ( e -- r | 0 )
  dup has-loose-bvars? if drop loose-exc lean-refuses exit then
  dup has-expr-mvar? if drop mvar-text kexc-text audit-refuses exit then
  locals-refused ;
\ Lean's refusal, or LeanForth's when the constant is missing because LeanForth gave no
\ verdict on its declaration (add-decl.fs's missing-noted).
: missing-refused ( exc -- r )
  kd kd-detail @ ?dup 0= if audit-refuses exit then
  0 kd kd-detail !  swap dec unanswered ;
\ (The term's constants are Lean's to refuse; its locals' types Lean never checks. Where
\ the imports are assumed the kernel meets a name without a constant as Lean's does.)
: const-refused ( e -- r | 0 )
  dup params-found  aq aq-params @ kd kd-params !  ks-assumes? kd kd-bare !
  aq aq-term @ scan ?dup if nip missing-refused exit then
  scan dup if dec s" the type of a local variable uses a constant that it cannot"
    no-answer then ;
: gap-refused ( e -- r | 0 )
  dup has-mvar? swap has-fvar? or dup if
    drop s" a metavariable or a loose variable is left in it or its context" no-answer
  then ;
\ The imported constants it needs, checked as a declaration's are. A refusal that is the
\ question's own is forgotten.
: need-refused ( e -- r | 0 )
  ks-need cl-ok? if 0 exit then need drop cl-forget unanswered ;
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
\ The terms under the mdata of every constant whose type, value or rules the kernel can
\ have copied into the answer: it looked it up by its name for that, and the check's
\ candidate has each look-up (kernel/environment.fs; one it had no room for: no answer).
: mdata-kept ( e -- ) aq aq-mdata mdatas-in ;
\ (The type of a projection is that of a field, out of its binder in the constructor's.)
: fields-kept ( e -- )
  begin dup expr-kind k-pi = while
    dup binding-domain mdata-kept binding-body repeat drop ;
\ (A normal form has nothing of a constant's type: whnf infers types for K and structure
\ eta alone, whose parameters the rule drops.)
: type-kept ( val kind -- )
  over val-type mdata-kept  info-ctor = if val-type fields-kept else drop then ;
: cinfo-mdata ( cinfo -- )
  dup cinfo-val swap cinfo-kind {: v k :}
  of-whnf? 0= if v k type-kept then  v k val-value ?dup if mdata-kept then
  k info-rec = if v recv-rules [: ( rule -- ) rule-rhs mdata-kept ;] list-each then ;
: look-mdata ( k -- )
  lf-look-at @ lf-look-name id>name  dup find+ ?dup if cinfo-mdata then  dec ;
: looks-read ( -- ) lf-cand-looked@ 0 ?do i look-mdata loop ;
: looked-mdata ( -- outcome )
  ['] looks-read read-with
  lf-env-cand lf-cand-lost @ if outcome-full else outcome-ok then ;
\ Only what reads the answer back may fail by itself: a THROW of a kernel word goes on.
: answer-read ( term -- outcome )
  locals-array ['] read-back catch if 2drop outcome-unsupported exit then
  aq aq-answer !  looked-mdata ;
\ What the question's own terms have under an mdata: its term and its locals' types and
\ values, with the free variables that the answer has.
: term-kept ( e -- ) aq aq-mdata mdatas-of-own ;
: local-kept ( i -- )
  dup local-type term-kept  local-value dup object? if term-kept else drop then ;
\ (whnf drops the mdata at the head of the term, and of each function applied there.)
: head-kept ( e -- )
  peeled dup app? if dup app-arg term-kept app-fn recurse else term-kept then ;
: asked-kept ( -- ) aq aq-term @ of-whnf? if head-kept else term-kept then ;
: own-kept ( -- ) asked-kept  locals# 0 ?do i local-kept loop ;
\ The kernel has refused the term: Lean's exception for it, if its place is found, and
\ whether a type in it that LeanForth made may lack an mdata.
: lacks? ( type -- flag ) false aq aq-mdata mdata-lost? ;
: made-lacks? ( -- flag )
  fault-made array-size 0= if false exit then
  own-kept  looked-mdata ok? if fault-made ['] lacks? array-first 0<> else true then ;
: fault-kept ( exc|0 -- )
  dup aq aq-answer !  if made-lacks? aq aq-lost ! then ;
: refused-there ( body outcome -- outcome )
  dup outcome-rejected = if
    swap aq aq-term @ swap aq aq-lctx @ ks-code term-fault fault-kept else nip then ;
\ The same of a declaration refused before with aq-code; the term is decl-term's.
: decl-job ( body -- outcome )
  0 0 0 aq aq-code @ lf-diag!
  aq aq-term @ swap aq aq-decl @ aq aq-code @ decl-fault fault-kept  outcome-rejected ;
\ The jobs. whnf and isDefEq want the term with free variables in it, as Lean has it.
: check-job ( body -- outcome )
  dup lf-minfer-walk ok-then? if nip answer-read else refused-there then ;
\ The same type without a check (Lean's infer_only): what it looks up is what the type
\ is made of, without the constants that check unfolds to compare two types.
: infer-job ( body -- outcome )
  true lf-minfer-aside !  lf-minfer-close ok-then? if lf-minfer-walk ok-then? if
    drop looked-mdata then then ;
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
: step-run ( e -- )
  outcome-unknown aq aq-outcome !
  question-cinfo dup default-fuel ['] question ks-ask dec
  aq aq-outcome @ ks-ended aq aq-outcome ! ;
\ The answer may lack an mdata that Lean's has: one of the question's own or of a
\ constant. For check, only when it still may with the constants that its type is made of.
: may-lack? ( -- flag )
  own-kept  aq aq-answer @  of-whnf?  aq aq-mdata mdata-lost? ;
: inferred? ( e -- flag )
  aq aq-mdata memo-free  ['] infer-job aq aq-job !  step-run  aq aq-outcome @ ok? ;
: lost-mdata? ( e -- flag ) {: e :}
  may-lack? 0= if false exit then
  of-check? 0= if true exit then
  e inferred? 0= may-lack? or ;
\ (A flag has no names or mdata to miss.)
: differences-noted ( e -- )
  lost-mdata? if lost-noted then  read-binders? if bare-noted then ;
\ The answer as Lean writes it, when that is known: the guess at the term's type
\ (guess.fs), or for whnf the term itself, if the answer is equal to it.
: lean-form ( answer -- answer' flag )
  aq aq-term @  of-check? 0= if named-as exit then
  ['] guess ['] guessed catch if 2drop 0 then typed-as ;
: exact? ( -- flag ) aq aq-answer @ lean-form  swap aq aq-answer ! ;
\ (Lean's cache of types can still have given it the names of another part of the term:
\ the code that asked is the file's own and can look at them, so it counts. That a reduced
\ type has another constant's names needs two constants whose types are equal but for
\ names, and is no more than told, as for every type whose names are made up: else each
\ question about a function whose type is a definition, `Monotone f`, would end with 2.)
: names-noted ( -- )
  of-check? read-binders? and 0= if exit then
  aq aq-term @ names-shared? if lost-noted then  names-lent? if bare-noted then ;
: answer-given ( e -- r )
  aq aq-answer @ object? if
    exact? if drop names-noted else differences-noted then else drop then
  aq aq-answer @ counted except-ok ;
: fault-noted ( -- ) fault-bare? if bare-noted then  aq aq-lost @ if lost-noted then ;
\ (A place that was not found: Lean's exception has terms that nobody gave.)
: kernel-refused ( -- r )
  aq aq-answer @ ?dup if fault-noted  counted except-error exit then
  lost-noted  ks-code rule-msg text-exc lean-refuses ;
: no-verdict-text ( -- s )
  ks-broken? if s" the kernel session has stopped" msg-new exit then
  ks-strayed ?dup if stray-text exit then
  s" its check ended without one: " msg-new aq aq-outcome @ outcome-text msg+ ;
\ (Lean's own exception for each question, when the kernel looked for a constant that the
\ Environment lacks.)
: refusal-answer ( -- r )
  unseen-exc ?dup if except-error exit then
  ks-code ruled? if kernel-refused else no-verdict-text unanswered then ;
: given ( e -- r )
  aq aq-outcome @ dup ok? if drop answer-given exit then nip
  outcome-rejected = if refusal-answer else no-verdict-text unanswered then ;
: step-taken ( e -- r )
  dup step-run given ;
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
: too-deep ( -- r ) s" it recursed too deep" no-answer ;
\ What a question leaves: the session as before, but for the checked imports. One that it
\ opened over an Environment without the quotient has too small a base for the file.
: let-go-of ( opened? -- )
  give-back asked-free kd kd-detail held-go
  if ks-own-base? ks-broken? 0= and if ks-close then then ;
\ The Environment that the file imported, when the question is about one made of it.
: imported-here ( -- kenv | 0 )
  file-kenv dup if dup imports-of kd kd-kenv @ imports-of <> if drop 0 then then ;
\ The Environment whose constants a question may bring into the session. (That of a
\ refused declaration asks for nothing new: the add has met them all, over the same one.)
: known-kenv ( -- kenv | 0 ) aq aq-decl @ if kd kd-kenv @ else imported-here then ;
: cut-off ( code -- r 0 | code )
  kss-open? if cl-forget then  dup deep? if drop too-deep 0 then ;
: guarded-asked ( -- r )
  kss-open? 0= {: new? :}
  known-kenv ['] reply ['] ks-apart catch dup if nip nip cut-off then
  new? let-go-of throw ;
: busy-answer ( kenv lctx e job ask -- r )   \ (aq is the running question's)
  nip >r dec dec dec s" the kernel is at work on a declaration" msg-new r> unanswered-of ;
: questioned ( kenv lctx e job ask -- r )
  aq-start 0 box default-fuel call-start ['] guarded-asked during-own ;

\ ---- Lean's exception for a declaration that the kernel refused (add-decl.fs): the
\ question is LeanForth's own, so what it tells and notes is taken back.
: decl-term ( decl -- e )   \ its type applied to its value, or to its type again
  dup decl-val swap decl-kind {: v k :}
  v val-type counted  v k val-value ?dup 0= if v val-type then counted expr-mk-app ;
: decl-asked ( kenv decl code -- r ) {: decl code :}
  0 box decl decl-term ['] decl-job asked-decl aq-start  decl aq aq-decl !
  code aq aq-code !  0 box default-fuel call-start  ['] guarded-asked during-own ;
: quietly ( i*x xt -- j*x )
  kernel-told@ io-refused-mask@ {: b l m :}
  execute  b l kernel-told!  m io-refused-mask! ;
: its-own ( r -- exc | 0 )   \ not an `other`, nor a limit
  dup 0 ctor-get {: r exc :}
  r obj-tag 0= exc object? and if exc obj-tag 12 < else false then
  if exc counted else 0 then  r dec ;
: settled-by ( exc exc'|0 -- exc'' )
  ?dup if swap dec fault-noted else lost-noted then ;
\ A refusal told as resting on Lean's stand-in for another declaration (add-decl.fs,
\ user-noted) stands when its terms show that it does not.
: reason-judged ( exc exc'|0 -- exc exc'|0 )
  dup 0= refusals 1- refusal@ refusal-code @ exit-rejected = or if exit then
  dup apart-for-sure? if over rejected-after-all then ;
: apart-settled ( exc -- exc' )
  kd kd-asks @  0 kd kd-asks !
  dup if kd kd-decl @ ks-code ['] decl-asked quietly its-own reason-judged then
  asked-decl aq aq-ask !  settled-by ;
\ Lean's own refusal of several members can be of another one, or in other words (a mutual
\ definition's own rules come before its members: kd-at 0); and the Environment in it has
\ an unsafe definition whose value is wrong. (kd-asks: the kernel refused it by a rule of
\ Lean's, though a stand-in can be why.)
: with-own? ( -- flag )
  kd kd-decl @ decl-kind kind-induct =  kd kd-at @ 0<> or  kd kd-own @ 0<> or
  kd kd-code @ exit-rejected =  kd kd-asks @ 0<> or and ;
: refusal-settled ( exc -- exc' )
  asked-decl aq aq-ask !  with-own? if lost-noted then
  kd kd-apart @ if apart-settled then ;
\ With `set_option diagnostics true` Lean's kernel counts what it unfolds into the
\ Environment that the add gives (Environment.diagnostics.enabled).
: counts-wanted? ( kenv -- flag )
  dup kenv-header if 1 ctor-get 1 cells ctor-get-uint8 0<> else drop false then ;
\ Lean's kernel, given a recursion depth, throws deepRecursion when it is more than 16
\ times as deep in its own calls (interrupt.cpp's scope_rec_depth), whatever is found
\ here. (Its addDecl gives the option maxRecDepth; a file's code can give any number.) A
\ walk that overflows the stacks counts as too deep.
: calls-allowed ( -- u ) kd kd-rec-depth @ 4 lshift ;
: may-pass? ( e -- flag ) calls-allowed nests-within? 0= ;
: goes-past? ( e -- flag ) calls-allowed aq aq-walked nests-past? ;
: decl-passes? ( -- flag )
  ['] may-pass? decl-first if ['] goes-past? decl-first else false then ;
\ (The comparisons count heartbeats, which are not Lean's.)
: too-deep-for-lean? ( -- flag )
  kd kd-rec-depth @ 0= if false exit then
  heartbeats@  ['] decl-passes? catch  aq aq-walked memo-free
  ?dup if dup deep? 0= if throw then drop true then  swap heartbeats! ;
\ (Of a name that is taken Lean's kernel says so before it looks at a term.)
: name-taken? ( r flag -- flag' ) if drop false else obj-tag 1 = then ;
: depth-settled ( r flag -- r flag )
  2dup name-taken? if exit then
  too-deep-for-lean? if asked-decl aq aq-ask ! lost-noted then ;
:noname ( r flag -- r' flag )
  depth-settled  dup 0= if swap refusal-settled swap exit then
  over counts-wanted? if asked-counts aq aq-ask ! lost-noted then ;
is add-settled

\ (This toKernelEnv may wait for a task; what follows it may not: BRIDGE.md.)
: answered ( env lctx e job ask -- r ) {: env lctx e job ask :}
  env to-kernel-env lctx e job ask
  ks-busy? if busy-answer exit then  ['] questioned unswitched ;
lf-rt set-current
: kernel-check ( env lctx e -- r ) ['] check-job asked-check answered ;
: kernel-whnf ( env lctx e -- r ) ['] whnf-job asked-whnf answered ;
: kernel-is-def-eq ( env lctx a b -- r )
  expr-mk-app ['] def-eq-job asked-def-eq answered ;
bridge-close
base !
