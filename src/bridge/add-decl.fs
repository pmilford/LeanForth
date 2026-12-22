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
\ a constant LeanForth's kernel did not check (one the environment has but
\ the session did not insert), quotient and inductive declarations. Unsafe
\ and partial declarations (ADR 0023) are checked in Lean's relaxed mode:
\ a constant of a class the declaration's mode does not allow is refused
\ (type_checker.cpp 109-117); a mutual one by add_mutual's rules and in
\ its two phases (environment.cpp 225-269), its own names known only to
\ the values, as an unsafe definition's is (163-179). What passes goes
\ into Lean's map as Lean's own would, and proves nothing (ks-relaxed?).
\ Then the kernel's run: a theorem whose type is not a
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
\ The kernel's run is not per context: ks-run drives check-run.fs's
\ module-level records (ck-state, ck-stage, ck-feeding-record,
\ ck-worker-feed, ck-snap, ck-out, ck-import and ck-line), which every add
\ writes, so adds run one at a time in the process (session.fs; a plan row
\ moves them into a context record before tasks or workers add).
\ rules is a table laid down while loading, read only after.

base @ decimal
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
  field: kd-visible         \ its visible ConstantInfos, an Array (owned while it runs)
  field: kd-params          \ the declaration's universe parameters (borrowed)
  field: kd-name            \ the declaration's name (borrowed)
  field: kd-mode            \ the check's DefinitionSafety: 0 unsafe, 1 safe, 2 partial
  field: kd-own             \ the declaration whose own names the audit knows, or 0
  field: kd-at              \ definitions of a mutual one already begun
end-structure
/kd context-record: kd
100000000 constant default-fuel
: fuel-of ( hb -- fuel ) ?dup 0= if default-fuel then ;
: counted ( x -- x ) dup inc ;
: kenv+ ( -- kenv ) kd kd-kenv @ counted ;
: find+ ( name -- cinfo | 0 ) kenv+ swap counted environment-find option-held ;
: text-exc ( s -- exc ) kexc-other ;
\ The text c-addr u with the declaration's name: "... 'n'" .
: named ( c-addr u -- s ) msg-new kd kd-name @ msg-name+ s" '" msg+ ;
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
: count-exc ( e params# -- exc )
  over const-name s" incorrect number of universe levels parameters for '" msg-new
  swap msg-name+
  s" ', #" msg+ swap msg-u+ s"  expected, #" msg+
  swap const-levels list-length msg-u+ s"  provided" msg+ text-exc ;
: unchecked-exc ( name -- exc )
  s" LeanForth: the constant '" msg-new swap msg-name+
  s" ' was not checked by LeanForth's kernel" msg+ text-exc ;
: counts? ( e params# -- flag ) swap const-levels list-length = ;
: given-exc ( e -- exc | 0 ) const-levels levels-exc ;
\ The declaration's own constant of that name, in the values (kd-own).
: own-of ( name val -- val | 0 ) tuck val-name name-eq 0= if drop 0 then ;
: own-in ( name list -- val | 0 )
  begin dup scalar? 0= while 2dup hd own-of ?dup if nip nip exit then tl repeat 2drop 0 ;
: own-val ( name -- val | 0 )
  kd kd-own @ ?dup 0= if drop 0 exit then
  dup decl-kind kind-mutual = if decl-defs own-in else decl-val own-of then ;
: own-exc ( e val -- exc | 0 )
  val-params list-length 2dup counts? if drop given-exc else count-exc then ;
\ infer_constant's bar: the mode's use of an unsafe or a partial constant.
: mode ( -- code ) kd kd-mode @ ;
: uses-unsafe ( -- c-addr u ) s" invalid declaration, it uses unsafe declaration '" ;
: uses-partial ( -- c-addr u )
  s" invalid declaration, safe declaration must not contain partial declaration '" ;
: bar-exc ( e cinfo -- exc | 0 )
  dup cinfo-unsafe? mode 0<> and if drop const-name uses-unsafe quoting text-exc exit then
  cinfo-partial? mode 1 = and
  if const-name uses-partial quoting text-exc else drop 0 then ;
: unknown-exc ( e -- exc ) const-name kenv+ swap counted kexc-unknown ;
: found-exc ( e cinfo -- exc | 0 )
  dup ks-inserted? 0= if drop const-name unchecked-exc exit then
  2dup params# counts? 0= if params# count-exc exit then
  over swap bar-exc ?dup if nip exit then given-exc ;
: const-exc ( e -- exc | 0 )
  dup const-name own-val ?dup if own-exc exit then
  dup const-name find+ ?dup if found-exc else unknown-exc then ;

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
: val-begun ( val -- ) dup val-name kd kd-name ! val-params kd kd-params ! ;
: value-audit ( val kind -- exc | 0 )
  val-value ?dup if expr-audit else 0 then ;
: terms-audit ( val kind -- exc | 0 )
  over val-type expr-audit ?dup if nip nip exit then value-audit ;
\ check_constant_val: the name, the universe parameters, the type.
: head-audit ( val -- exc | 0 )
  dup val-begun declared ?dup if nip exit then
  dup val-params repeated ?dup if nip repeated-exc exit then val-type expr-audit ;
\ A declaration given alone: checked as unsafe only when it is an unsafe
\ definition or axiom (environment.cpp 152-190, 211-223: an opaque and a
\ partial definition are checked as safe ones); an unsafe definition's
\ value may name the definition.
: lone-mode ( val kind -- code )
  dup kind-axiom = over kind-defn = or if val-safety 0= else 2drop false then
  if 0 else 1 then ;
: own-shown? ( kind -- flag ) kind-defn = mode 0= and ;
: lone-audit ( decl -- exc | 0 )
  dup decl-val over decl-kind {: decl v k :}
  v k lone-mode kd kd-mode ! v head-audit ?dup if exit then
  k own-shown? if decl kd kd-own ! then v k value-audit ;

\ ---- Mutual definitions (add_mutual), quotients and inductive types.
: safety-of ( list -- code ) hd kind-defn val-safety ;
: empty-text ( -- c-addr u ) s" invalid empty mutual definition" ;
: safe-text ( -- c-addr u )
  s" invalid mutual definition, declaration is not tagged as unsafe/partial" ;
: mixed-text ( -- c-addr u )
  s" invalid mutual definition, declarations must have the same safety annotation" ;
: params-text ( -- s )
  s" invalid mutual definition, declarations must have the same " msg-new
  s" universe level parameters" msg+ ;
: twice-text ( -- c-addr u )
  s" invalid mutual definition, duplicate declaration name '" ;
: same-names? ( list list' -- flag )
  begin over scalar? over scalar? or 0= while
    over hd over hd name-eq 0= if 2drop false exit then tl swap tl swap repeat
  scalar? swap scalar? and ;
\ Whether one of the first n definitions of a list has val's name.
: named-before? ( val list n -- flag )
  0 ?do 2dup hd val-name swap val-name name-eq if 2drop true unloop exit then tl loop
  2drop false ;
\ The definitions' own rules and headers, one after another; then, their
\ names known, the values.
: alike-exc ( list val -- exc | 0 )
  dup kind-defn val-safety mode <> if 2drop mixed-text kexc-text exit then
  val-params swap hd val-params same-names? if 0 else params-text text-exc then ;
: member-head ( list val -- exc | 0 )
  2dup alike-exc ?dup if nip nip exit then
  tuck swap kd kd-at @ named-before? if val-name twice-text quoting text-exc exit then
  1 kd kd-at +! head-audit ;
: member-heads ( list -- exc | 0 )
  dup begin dup scalar? 0= while
    2dup hd member-head ?dup if nip nip exit then tl repeat
  2drop 0 ;
: member-value ( val -- exc | 0 ) dup val-begun kind-defn value-audit ;
: mutual-audit ( decl -- exc | 0 )
  dup decl-defs dup scalar? if 2drop empty-text kexc-text exit then
  dup safety-of dup kd kd-mode ! 1 = if 2drop safe-text kexc-text exit then
  dup member-heads ?dup if nip nip exit then
  swap kd kd-own ! ['] member-value list-first ;
: mutual? ( decl -- flag ) decl-kind kind-mutual = ;
: audit ( decl -- exc | 0 )
  0 kd kd-own ! 0 kd kd-at ! dup mutual? if mutual-audit else lone-audit then ;
\ The definition or other Val that stands for a declaration in a refusal.
: decl-first ( decl -- val ) dup mutual? if decl-defs hd else decl-val then ;
: other-kind ( -- c-addr u )
  s" LeanForth: quotient and inductive declarations are not supported yet" ;
: checkable? ( decl -- flag ) decl-kind dup simple-kind? swap kind-mutual = or ;
: kind-exc ( decl -- exc ) drop other-kind kexc-text ;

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
  dup rules lf-diag-entry-in lf-diag-entry-name ?dup if msg-new nip exit then drop
  s" LeanForth: LeanForth's kernel refused it, diagnostic " msg-new swap msg-u+ ;
: loose-text ( -- c-addr u )
  s" type checker does not support loose bound variables, "
  s" replace them with free variables before invoking it" ;
: loose-exc ( -- exc ) loose-text 2>r msg-new 2r> msg+ text-exc ;
: not-prop-exc ( val -- exc )
  kenv+ swap dup val-name counted swap val-type counted kexc-not-prop ;
: refused-exc ( val -- exc )
  ks-code lf-diag-not-proposition = if not-prop-exc exit then drop
  ks-code lf-diag-out-of-scope = if loose-exc exit then
  ks-code rule-msg s"  in declaration '" msg+ kd kd-name @ msg-name+ s" '" msg+ text-exc ;
: no-verdict ( outcome -- exc )
  s" LeanForth: the kernel's run of '" named s"  ended without a verdict: " msg+
  swap outcome-text msg+ text-exc ;
\ The visible constant whose re-check failed: the failed slot's, else (a stage refused
\ before its slots) the first that names a constant out of view (one replaced by an
\ object the session did not insert), its own universe parameters declared.
: visible ( -- array | 0 ) kd kd-visible @ ;
: out-of-view? ( cinfo -- flag )
  dup obj-tag swap 0 ctor-get dup val-params kd kd-params ! swap terms-audit
  dup if dec true then ;
: culprit ( -- slot | -1 )
  0 kd kd-mode ! 0 kd kd-own ! visible ?dup 0= if -1 exit then
  dup array-size ks-slot tuck u> if nip exit then drop ['] out-of-view? array-index ;
: seen-text ( outcome slot -- s )
  visible swap array-uget-borrowed cinfo-name
  s" LeanForth: the kernel's re-check of the visible constant '" msg-new swap msg-name+
  s" ' failed: " msg+ swap outcome-text msg+ ;
: seen-exc ( outcome slot -- exc )
  seen-text s" ; '" msg+ kd kd-name @ msg-name+ s" ' is not added" msg+ text-exc ;
: unowned ( outcome -- exc ) culprit dup 0< if drop no-verdict else seen-exc then ;
: undecided-exc ( -- exc )
  s" LeanForth: LeanForth's kernel gave no verdict on '" named text-exc ;
: limit-exc ( outcome -- exc | 0 )
  dup outcome-exhausted = if drop kexc-timeout exit then
  outcome-full = if kexc-memory else 0 then ;
: outcome-exc ( val outcome -- exc )
  dup limit-exc ?dup if nip nip exit then ks-own? 0= if nip unowned exit then
  dup outcome-rejected = swap outcome-invalid = or if refused-exc exit then
  drop undecided-exc ;
\ A THROW of the data or return stack's overflow is Lean's deep recursion.
: deep? ( code -- flag ) dup -3 = swap -5 = or ;

\ ---- The add, on the call's Kernel.Environment: (kenv' true) or (exc false).
: cancelled? ( opt -- flag )
  dup scalar? if drop false exit then 0 ctor-get 0 box token-set? 0<> ;
: release ( -- ) kd kd-visible @ ?dup if dec then 0 kd kd-visible ! ;
: give-back ( -- ) release kd kd-kenv @ dec ;
: refusal ( decl outcome -- exc false )
  swap decl-first dup val-begun swap outcome-exc release kd kd-kenv @ dec false ;
\ What Lean's own add puts into its map: the declaration, or every
\ definition of a mutual one in order, accepted or relaxed.
: defs-inserted ( kenv list -- kenv' )
  begin dup scalar? 0= while
    tuck dup hd kind-defn rot member-mark ks-insert swap tl repeat drop ;
: lone-inserted ( kenv decl -- kenv' )
  dup decl-val swap decl-kind 2dup alone-mark ks-insert ;
: all-inserted ( decl -- kenv' true )
  release kd kd-kenv @ swap
  dup mutual? if decl-defs defs-inserted else lone-inserted then true ;
: checked ( decl fuel -- r flag )
  over swap kd kd-visible @ -rot ks-run
  dup ok? ks-relaxed? or if drop all-inserted exit then refusal ;
: audited ( decl fuel -- r flag )
  over audit ?dup if nip nip give-back false exit then checked ;
: kadd ( kenv decl fuel cancel -- r flag ) {: kenv decl fuel cancel :}
  kenv kd kd-kenv ! 0 kd kd-visible ! ks-unjudged
  cancel cancelled? if kenv dec kexc-interrupted false exit then
  decl checkable? 0= if decl kind-exc kenv dec false exit then
  kenv ks-visible kd kd-visible ! decl fuel audited ;
\ The add, a THROW of the stacks' overflow (the audit's walks and the kernel recurse;
\ kd holds what is owned until ks-insert, which does not recurse) as deepRecursion.
: thrown ( code -- exc false )
  dup deep? 0= if throw then drop give-back kexc-deep false ;
: guarded ( kenv decl fuel cancel -- r flag )
  ['] kadd catch ?dup if nip nip nip nip thrown then ;
: as-except ( r flag -- except ) if except-ok else except-error then ;
: no-check ( x decl -- except )
  drop dec s" LeanForth: declarations are not added without LeanForth's kernel check"
  kexc-text except-error ;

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
