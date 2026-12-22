\ Lean 4.35.0's kernel entry points for declarations, as runtime words of
\ lf-rt over LeanForth's kernel (docs/development/BRIDGE.md, "Adding
\ declarations"): what elab_environment.cpp and environment.cpp do for
\ Lean.Environment.addDeclCheck and Kernel.Environment.addDeclCore, with
\ LeanForth's kernel doing the check (bridge/session.fs) and Lean's own map
\ (lean_environment_add) holding what it accepted. Untrusted but for the
\ verdict and the insert, which are session.fs's: every refusal here is an
\ Except.error, and nothing is ever added that the kernel did not accept.
\
\ elab-add-decl ( env hb rec decl cancel -- r ) lean_elab_add_decl: env
\ (owned) to its kernel environment (Lean's export toKernelEnv), the
\ declaration added there, then Lean's updateBaseAfterKernelAdd; r is
\ Except.ok of the new Environment, or Except.error of a Kernel.Exception.
\ add-decl ( kenv hb rec decl cancel -- r ) lean_add_decl, the same on a
\ Kernel.Environment. decl and cancel (an Option IO.CancelToken) are
\ borrowed; hb is the heartbeat limit (a raw USize; 0 for none), each
\ check's fuel (100,000,000 for 0); rec, the recursion depth, is not used.
\ elab-add-decl-without-checking ( env decl -- r ) and
\ add-decl-without-checking ( kenv decl -- r ) always refuse (Except.error):
\ nothing is added without LeanForth's kernel (Lean's debug.skipKernelTC
\ comes here too).
\
\ The order of the checks is Lean's (environment.cpp add_axiom ...
\ add_opaque, check_constant_val, type_checker.cpp infer_constant and
\ check_level), each with Lean's exception: the name already declared
\ (alreadyDeclared); a universe parameter twice (other); then for the type,
\ then the value: a metavariable (declHasMVars), a free variable
\ (declHasFVars), and, walking it in for_each order, a constant the
\ environment lacks (unknownConstant), the wrong number of universe levels
\ for a constant (other), a universe parameter not declared (other). Then
\ LeanForth's own refusals, each an `other` whose text starts "LeanForth:":
\ an unsafe or partial declaration, a constant it uses that LeanForth's
\ kernel does not accept (each is checked when a declaration first needs
\ it, with all it needs: session.fs's ks-need), quotient
\ and inductive declarations, and every mutual block (Lean's own messages
\ for an empty one, a safe one and mixed safety; unsafe and partial ones
\ are not supported). Then the kernel's run: a theorem whose type is not a
\ proposition is thmTypeIsNotProp; fuel out is deterministicTimeout; a store
\ full is excessiveMemory; a THROW of stack overflow (-3, -5) is
\ deepRecursion; a cancel token set before the run is interrupted; any
\ other refusal is `other` with Lean's heading of the rule and the
\ declaration's name ("application type mismatch in declaration 'f'"),
\ without the terms Lean prints (BRIDGE.md lists each difference).
\
\ Example (the seeds of Lean loaded and bound): the elaborator's own call,
\   env 0 0 decl 0 box elab-add-decl   \ Except.ok env' or Except.error x
\
\ State: one context record, kd (the call's Kernel.Environment, visible
\ ConstantInfos, and the declaration's name and universe parameters, which
\ the audit's walk callbacks read there rather than in the walk record:
\ walk-new's record has no room for them); one call at a time in a context.
\ The refusals are kept there too, for a report: refusals ( -- n ),
\ refusal@ ( k -- a-addr ) a /refusal record, refusals-free ( -- ).
\ The kernel's environment is one a process, so a session of another
\ context stops this one's (session.fs's ks-broken?).
\ rules is a table laid down while loading, read only after.

base @ decimal
require ../lib/slab.fs
require ../cli/tally.fs
require ./replace.fs
require ./kexc.fs
require ./session.fs

bridge-open
import: to-kernel-env Lean.Environment.toKernelEnv
import: update-base _private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd
\ Not by its C name, lean_io_cancel_token_is_set: that is isSetExport, which takes the
\ token owned. The Lean function takes ( tk world -- u8 ), the token borrowed.
import: token-set? IO.CancelToken.isSet
lf-bridge-private set-current
begin-structure /kd
  field: kd-kenv            \ the call's Kernel.Environment (owned while it runs)
  field: kd-params          \ the declaration's universe parameters (borrowed)
  field: kd-name            \ the declaration's name (borrowed)
  field: kd-code            \ the call's exit code, should it refuse (cli/tally.fs)
  field: kd-detail          \ why LeanForth did not check it, a String, or 0
  /slab +field kd-refused   \ the refusals so far: /refusal each
end-structure
lf-bridge set-current
begin-structure /refusal
  field: refusal-name       \ the declaration's Name (held)
  field: refusal-code       \ its exit code
  field: refusal-text       \ why, a String (held)
  field: refusal-checked    \ true: refused by Lean's rules; false: not checked
end-structure
\ Lean's own kernel refuses it too: the declaration is wrong. Else the reason is
\ LeanForth's own (not supported, a limit, an import refused): the run may no longer be
\ Lean's.
: refusal-lean? ( a-addr -- flag )
  dup refusal-checked @ 0<> swap refusal-code @ exit-rejected = and ;
lf-bridge-private set-current
/kd context-record: kd
: refusal-free ( a-addr -- ) dup refusal-name held-go refusal-text held-go ;
lf-bridge set-current
: refusals ( -- n ) kd kd-refused slab-count ;
: refusal@ ( k -- a-addr ) kd kd-refused slab-at ;
: refusals-free ( -- )
  refusals 0 ?do i refusal@ refusal-free loop kd kd-refused slab-free ;
' refusals-free context-teardown
lf-bridge-private set-current
100000000 constant default-fuel
: fuel-of ( hb -- fuel ) ?dup 0= if default-fuel then ;
: kenv+ ( -- kenv ) kd kd-kenv @ counted ;
: find+ ( name -- cinfo | 0 ) kenv+ swap counted environment-find option-held ;
: text-exc ( s -- exc ) kexc-other ;
\ The text c-addr u with the declaration's name: "... 'n'" .
: named ( c-addr u -- s ) msg-new kd kd-name @ msg-name+ s" '" msg+ ;
\ Not checked, for the reason s and with the exit code: Lean's exception, the reason kept.
: unchecked-exc ( s code -- exc )
  kd kd-code ! dup kd kd-detail ! string-text 2>r
  s" LeanForth: '" named s"  is not checked: " msg+ 2r> msg+ text-exc ;
\ The text c-addr u, then the name n and a quote: "... 'n'" .
: quoting ( name c-addr u -- s ) msg-new swap msg-name+ s" '" msg+ ;

\ ---- Universe parameters.
: member? ( name list -- flag )
  begin dup scalar? 0= while 2dup hd name-eq if 2drop true exit then tl repeat
  2drop false ;
: repeated ( list -- name | 0 )
  begin dup scalar? 0= while dup hd over tl member? if hd exit then tl repeat drop 0 ;
: repeated-exc ( name -- exc )
  s" failed to add declaration to environment, duplicate universe level parameter: '"
  quoting text-exc ;
\ The first universe parameter of l not declared, or 0 (C++'s get_undef_param).
: param-undeclared ( l -- name | 0 ) level-arg dup kd kd-params @ member? if drop 0 then ;
: undeclared ( l -- name | 0 )
  dup scalar? if drop 0 exit then dup level-kind case l-succ of level-arg recurse endof
    l-param of param-undeclared endof l-mvar of drop 0 endof
    drop dup level-arg recurse ?dup if nip else level-rhs recurse then 0 endcase ;
: undefined-text ( -- c-addr u )
  s" invalid reference to undefined universe level parameter" ;
: undeclared-exc ( name -- exc )
  undefined-text msg-new s"  '" msg+ swap msg-name+ s" '" msg+ text-exc ;
: level-exc ( l -- exc | 0 ) undeclared dup if undeclared-exc then ;
: levels-exc ( list -- exc | 0 ) ['] level-exc list-first ;

\ ---- Constants (infer_constant's order: unknown, the count, each level).
: params# ( cinfo -- u ) 0 ctor-get val-params list-length ;
: count-exc ( e cinfo -- exc )
  over const-name s" incorrect number of universe levels parameters for '" msg-new
  swap msg-name+
  s" ', #" msg+ swap params# msg-u+ s"  expected, #" msg+
  swap const-levels list-length msg-u+ s"  provided" msg+ text-exc ;
: counts? ( e cinfo -- flag ) params# swap const-levels list-length = ;
: unknown-exc ( e -- exc ) const-name kenv+ swap counted kexc-unknown ;
: const-exc ( e -- exc | 0 )
  dup const-name find+ ?dup 0= if unknown-exc exit then
  2dup counts? 0= if count-exc exit then drop const-levels levels-exc ;

\ ---- The walk of an expression: the first refusal, kept in walk-n.
: scan-step ( e w -- flag ) {: e w :}
  w walk-n @ if false exit then
  e expr-kind k-const = if e const-exc w walk-n ! false exit then
  e expr-kind k-sort = if e sort-level level-exc w walk-n ! false exit then true ;
: scan ( e -- exc | 0 ) ['] scan-step walk-new walk-nodes walk-partial walk-each ;
: holes ( name e -- exc | 0 ) {: n e :}
  e has-mvar? if kenv+ n counted e counted kexc-mvars exit then
  e has-fvar? if kenv+ n counted e counted kexc-fvars exit then 0 ;
: expr-audit ( e -- exc | 0 ) kd kd-name @ over holes ?dup if nip exit then scan ;

\ ---- A declaration of one Val.
: declared ( -- exc | 0 )
  kd kd-name @ find+ if kenv+ kd kd-name @ counted kexc-declared else 0 then ;
: unsafe-exc ( code -- exc )
  if s" partial declarations are not supported yet"
  else s" unsafe declarations are not supported yet" then
  msg-new exit-undecided unchecked-exc ;
: ?unsafe ( code -- exc | 0 ) dup 1 = if drop 0 else unsafe-exc then ;
: terms-audit ( val kind -- exc | 0 )
  over val-type expr-audit ?dup if nip nip exit then
  val-value ?dup if expr-audit else 0 then ;
: audit ( val kind -- exc | 0 ) {: v k :}
  v val-name kd kd-name ! v val-params kd kd-params ! declared ?dup if exit then
  v val-params repeated ?dup if repeated-exc exit then
  v k val-safety ?unsafe ?dup if exit then v k terms-audit ;

\ ---- What the declaration needs: every constant its type and value use, checked before
\ it
\ (bridge/session.fs's ks-need); the first that failed, in this call or an earlier one.
\ How a constant failed, and the exit code.
\ (Without a reason of the closure's; by the outcome.)
texts-begin
  s" ', which was not refused" text,
  s" ', which LeanForth's kernel refused as malformed" text,
  s" ', whose check ran out of fuel" text,
  s" ', which LeanForth cannot decide" text,
  s" ', which LeanForth's kernel rejected" text,
  s" ', which LeanForth cannot check yet" text,
  s" ', whose check ran out of memory" text,
texts-end constant failures-how
: failed-how ( outcome -- c-addr u ) failures-how texts-at ;
: need-text ( -- s )
  s" it uses the imported '" msg-new cl-culprit ?dup 0= if 0 box then msg-name+
  cl-reason ?dup if swap s" ': " msg+ swap string-text msg+ exit then
  cl-outcome failed-how msg+ ;
: need-code ( -- code ) cl-outcome outcome>code ;
: needs-exc ( val kind -- exc | 0 )
  over val-type ks-need val-value ?dup if ks-need then
  cl-ok? if 0 exit then need-text need-code unchecked-exc cl-again ;

\ ---- Mutual blocks, quotients and inductive types (never to the kernel in this slice).
: other-safety? ( code list -- flag )
  begin dup scalar? 0= while 2dup hd kind-defn val-safety <> if 2drop true exit then
  tl repeat 2drop false ;
: safety-of ( list -- code ) hd kind-defn val-safety ;
: empty-text ( -- c-addr u ) s" invalid empty mutual definition" ;
: safe-text ( -- c-addr u )
  s" invalid mutual definition, declaration is not tagged as unsafe/partial" ;
: mixed-text ( -- c-addr u )
  s" invalid mutual definition, declarations must have the same safety annotation" ;
: unsafe-mutual ( -- c-addr u )
  s" unsafe and partial mutual definitions are not supported yet" ;
: mutual-exc ( list -- exc )
  dup scalar? if drop empty-text kexc-text exit then
  dup safety-of 1 = if drop safe-text kexc-text exit then
  dup safety-of swap other-safety? if mixed-text kexc-text exit then
  unsafe-mutual msg-new exit-undecided unchecked-exc ;
: other-kind ( -- c-addr u )
  s" quotient and inductive declarations are not supported yet" ;
: kind-exc ( decl -- exc )
  dup decl-kind kind-mutual = if decl-defs mutual-exc exit then
  drop other-kind msg-new exit-undecided unchecked-exc ;
\ The name a declaration is reported by: a block's first; none for the quotient.
: block-name ( list -- name | 0 )
  dup scalar? if drop 0 box else hd 0 ctor-get then ;
: decl-name ( decl -- name )
  dup scalar? if drop 0 box exit then dup decl-kind case
    kind-mutual of decl-defs dup scalar? if drop 0 box else hd val-name then endof
    kind-induct of 2 ctor-get block-name endof
    drop decl-val val-name 0 endcase ;

\ ---- The kernel's verdict as Lean's exception.
\ Lean's heading of the rule each diagnostic code reports (type_checker.cpp's
\ and environment.cpp's exceptions), in core/diagnostics.fs's catalogue
\ layout; the last entry, lf-diag-none, has no text and stands for every
\ other code.
create rules
  lf-diag-type-expected s" type expected" lf-diag-entry,
  lf-diag-domain-type s" type expected" lf-diag-entry,
  lf-diag-body-type s" type expected" lf-diag-entry,
  lf-diag-function-expected s" function expected" lf-diag-entry,
  lf-diag-invalid-proj s" invalid projection" lf-diag-entry,
  lf-diag-argument-apart s" application type mismatch" lf-diag-entry,
  lf-diag-value-apart s" declaration type mismatch" lf-diag-entry,
  lf-diag-let-value-apart s" declaration type mismatch" lf-diag-entry,
  lf-diag-already-declared s" already declared" lf-diag-entry,
  lf-diag-level-count s" incorrect number of universe levels" lf-diag-entry,
  lf-diag-not-defeq s" type mismatch" lf-diag-entry,
  lf-diag-undeclared-param undefined-text lf-diag-entry,
  lf-diag-duplicate-param s" duplicate universe level parameter" lf-diag-entry,
  lf-diag-none 0 0 lf-diag-entry,
: rule-msg ( code -- s )
  rules lf-diag-entry-in lf-diag-entry-name msg-new ;
: ruled? ( code -- flag ) rules lf-diag-entry-in lf-diag-entry-code lf-diag-none <> ;
\ A code that is no rule of Lean's here (an unknown constant, after the audit found each
\ one in Lean's map): a refusal of LeanForth's own.
: own-exc ( -- exc )
  s" LeanForth's kernel refused it (" msg-new ks-code lf-diag-name msg+ s" )" msg+
  exit-rejected unchecked-exc ;
: loose-exc ( -- exc )
  s" type checker does not support loose bound variables, " msg-new
  s" replace them with free variables before invoking it" msg+ text-exc ;
: not-prop-exc ( val -- exc )
  kenv+ swap dup val-name counted swap val-type counted kexc-not-prop ;
: refused-exc ( val -- exc )
  ks-code lf-diag-not-proposition = if not-prop-exc exit then drop
  ks-code lf-diag-out-of-scope = if loose-exc exit then
  ks-code ruled? 0= if own-exc exit then
  ks-code rule-msg s"  in declaration '" msg+ kd kd-name @ msg-name+ s" '" msg+ text-exc ;
: no-verdict ( outcome -- exc )
  s" the kernel's step ended without a verdict: " msg-new over outcome-text msg+
  swap outcome>code unchecked-exc ;
: undecided-exc ( outcome -- exc )
  s" LeanForth's kernel gave no verdict" msg-new swap outcome>code unchecked-exc ;
: broken-exc ( -- exc )
  s" the kernel session has stopped, and nothing after that is checked" msg-new
  exit-fault unchecked-exc ;
: limit-exc ( outcome -- exc | 0 )
  dup outcome-exhausted = if drop kexc-timeout exit then
  outcome-full = if kexc-memory else 0 then ;
: limited ( outcome -- exc | 0 ) limit-exc dup if exit-limit kd kd-code ! then ;
: verdict-exc ( val outcome -- exc )
  ks-slot 0< if nip no-verdict exit then
  dup outcome-rejected = over outcome-invalid = or if drop refused-exc exit then
  nip undecided-exc ;
: outcome-exc ( val outcome -- exc )
  ks-broken? if 2drop broken-exc exit then
  dup limited ?dup if nip nip exit then verdict-exc ;
\ A THROW of the data or return stack's overflow is Lean's deep recursion.
: deep? ( code -- flag ) dup -3 = swap -5 = or ;

\ ---- The refusals, kept for the command's report (cli/elab.fs): a refusal that Lean's
\ own
\ code goes on after is still one.
\ Lean.Kernel.Exception's constructors, by tag; `other`, 12, has its own text.
texts-begin
  s" it uses an unknown constant" text,
  s" its name is already declared" text,
  s" its type is not the declared one" text,
  s" it has metavariables" text,
  s" it has free variables" text,
  s" refused" text,  s" refused" text,  s" refused" text,
  s" refused" text,  s" refused" text,  s" refused" text,
  s" the type of a theorem is not a proposition" text,
  s" refused" text,
  s" out of fuel" text,
  s" out of memory" text,
  s" too deep a recursion" text,
  s" interrupted" text,
texts-end constant exc-reasons
: exc-reason ( exc -- s )
  dup scalar? 0= if dup obj-tag 12 = if 0 ctor-get counted exit then then
  obj-tag exc-reasons texts-at msg-new ;
: refusal+ ( -- a-addr )
  kd kd-refused slab-live? 0= if
    /refusal dup slab-limit-max kd kd-refused slab-init ?room then
  kd kd-refused slab-claim-one ?room ;
: kept-refusal ( exc -- exc )
  refusal+ {: r :}
  kd kd-name @ counted r refusal-name !  kd kd-code @ r refusal-code !
  kd kd-detail @ 0= r refusal-checked !
  kd kd-detail @ ?dup 0= if dup exc-reason then r refusal-text !  0 kd kd-detail ! ;

\ ---- The add, on the call's Kernel.Environment: (kenv' true) or (exc false).
: cancelled? ( opt -- flag )
  dup scalar? if drop false exit then 0 ctor-get 0 box token-set? 0<> ;
: give-back ( -- ) ks-leave kd kd-kenv held-go ;
: decl-vk ( decl -- val kind ) dup decl-val swap decl-kind ;
: refusal ( decl outcome -- exc false )
  swap decl-val swap outcome-exc give-back false ;
: accepted ( decl -- kenv' true )
  ks-leave kd kd-kenv @ 0 kd kd-kenv ! swap decl-vk ks-insert true ;
: checked ( decl fuel -- r flag )
  over swap ks-run dup ok? if drop accepted exit then refusal ;
\ Lean's checks, then what it needs, then the kernel's.
: simple ( decl fuel -- r flag )
  over decl-vk audit ?dup if nip nip give-back false exit then
  over decl-vk needs-exc ?dup if nip nip give-back false exit then checked ;
: unopened ( decl fuel outcome -- exc false )
  nip nip ks-broken? if drop broken-exc else
    dup limited ?dup if nip else no-verdict then then give-back false ;
: call-start ( kenv decl -- )
  decl-name kd kd-name ! kd kd-kenv ! exit-rejected kd kd-code ! 0 kd kd-detail ! ;
: interrupted ( -- exc false )
  give-back exit-limit kd kd-code ! kexc-interrupted false ;
: kadd ( kenv decl fuel cancel -- r flag ) {: kenv decl fuel cancel :}
  kenv decl call-start  cancel cancelled? if interrupted exit then
  decl decl-kind simple-kind? 0= if decl kind-exc give-back false exit then
  decl fuel kenv ks-enter dup ok? if drop simple else unopened then ;
\ The add, a THROW of the stacks' overflow (the audit's and the writer's walks recurse; kd
\ holds what is owned until ks-insert, which does not recurse) as deepRecursion: the
\ constants met and not written then failed too.
: closure-stopped ( -- )
  kss-open? if
    s" its walk recursed too deep" msg-new outcome-full cl-refuse cl-again then ;
: thrown ( code -- exc false )
  dup deep? 0= if throw then drop closure-stopped give-back
  exit-limit kd kd-code ! kexc-deep false ;
: guarded ( kenv decl fuel cancel -- r flag )
  ['] kadd catch ?dup if nip nip nip nip thrown then
  dup 0= if swap kept-refusal swap then ;
: as-except ( r flag -- except ) if except-ok else except-error then ;
: no-check ( x decl -- except )
  over swap call-start s" declarations are not added without LeanForth's kernel check"
  msg-new exit-undecided unchecked-exc kept-refusal swap dec 0 kd kd-kenv ! except-error ;

lf-rt set-current
: add-decl ( kenv hb rec decl cancel -- r )
  rot drop rot fuel-of swap guarded as-except ;
: elab-add-decl ( env hb rec decl cancel -- r ) {: env hb rec decl cancel :}
  env counted to-kernel-env decl hb fuel-of cancel guarded
  if env swap decl counted update-base except-ok else env dec except-error then ;
: add-decl-without-checking ( kenv decl -- r ) no-check ;
: elab-add-decl-without-checking ( env decl -- r ) no-check ;
bridge-close
base !
