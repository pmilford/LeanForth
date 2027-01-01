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
\ check's fuel at heartbeat-steps a heartbeat (default-fuel, session.fs, for 0); rec, the
\ recursion depth, limits nothing
\ here: bridge/ask.fs tells when the declaration nests deeper.
\ elab-add-decl-without-checking ( env decl -- r ) and
\ add-decl-without-checking ( kenv decl -- r ): Lean's code asks for no check
\ (debug.skipKernelTC, which Lean sets itself while it makes an equation lemma),
\ and the kernel checks all the same, with the default fuel: nothing is added
\ without it. What it refuses is never counted as refused by Lean too.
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
\ a constant it uses that LeanForth's kernel does not accept (each is
\ checked when a declaration first needs it, with all it needs: session.fs's
\ ks-need), an imported constant that is unsafe or partial and that the
\ declaration names itself, and the quotient over
\ an unsafe Eq. `init_quot` (ADR 0037) adds the quotient's four constants, all or
\ none. Unsafe and partial declarations (ADR 0023) are checked in
\ Lean's relaxed mode: a constant of a class the declaration's mode does
\ not allow is refused (type_checker.cpp 109-117); a mutual one by
\ add_mutual's rules and in its two phases
\ (environment.cpp 225-269), its own names known only to the values, as an
\ unsafe definition's is (163-179). What passes goes into Lean's map as
\ Lean's own would, and proves nothing (ks-relaxed?).
\ An inductive block's types, then its constructors, are
\ audited in the same way, and what they name is checked; inductive.fs then
\ builds its recursors, and one step of the session checks the types,
\ constructors and recursors together: all of them are inserted, in that
\ order, or none. (The step the builder asks the kernel for first, without
\ recursors, is a branch no later set names.) Then the kernel's run: a
\ theorem whose type is not a proposition is thmTypeIsNotProp; fuel out is
\ deterministicTimeout; a store full is excessiveMemory; a THROW of stack overflow (-3,
\ -5) is deepRecursion; a cancel token set before the run is interrupted; any other
\ refusal is `other` with Lean's heading of the rule and the declaration's name
\ ("application type mismatch in declaration 'f'"), without the terms Lean prints
\ (BRIDGE.md lists each difference).
\
\ Example (the seeds of Lean loaded and bound): the elaborator's own call,
\   env 0 0 decl 0 box elab-add-decl   \ Except.ok env' or Except.error x
\
\ State: one context record, kd (the call's Kernel.Environment, the
\ declaration's ConstantInfos, its name and universe parameters, which
\ the audit's walk callbacks read there rather than in the walk record:
\ walk-new's record has no room for them); one call at a time in a context.
\ The refusals are kept there too, for a report: refusals ( -- n ),
\ refusal@ ( k -- a-addr ) a /refusal record, refusals-free ( -- ).
\ An Environment that shows its imports without their hidden parts is refused, unless
\ exported-view! ( flag -- ) said that the file is one with a `module` header.
\ header-module? ( header -- flag ): an EnvironmentHeader says so.
\ The kernel's environment is one a process, so a session of another
\ context stops this one's (session.fs's ks-broken?).
\ rules, block-rules and named-rules are tables laid down while loading, read
\ only after.

base @ decimal
require ../rt/tasks.fs
require ../lib/slab.fs
require ../lib/find.fs
require ../lib/exit-code.fs
require ./replace.fs
require ./kexc.fs
require ./session.fs
require ./inductive.fs
require ./quot-decl.fs

bridge-open
import: quot-init? _private.Lean.Environment.0.Lean.Kernel.Environment.isQuotInit
import: quot-init! _private.Lean.Environment.0.Lean.Kernel.Environment.markQuotInit
import: to-kernel-env Lean.Environment.toKernelEnv
import: update-base _private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd
\ Not by its C name, lean_io_cancel_token_is_set: that is isSetExport, which takes the
\ token owned. The Lean function takes ( tk world -- u8 ), the token borrowed.
import: token-set? IO.CancelToken.isSet
lf-bridge-private set-current
-4137 constant ask-refused   \ THROW code: the kernel refused the block ib-build asked of
begin-structure /kd
  field: kd-kenv            \ the call's Kernel.Environment (owned while it runs)
  field: kd-decl            \ the declaration (borrowed)
  field: kd-fuel            \ each check's
  field: kd-run             \ the declaration's ConstantInfos, a Lean Array (owned), or 0
  field: kd-types           \ the names of the block's types, a List (owned)
  field: kd-asked           \ the outcome of a block refused when ib-build asked
  field: kd-params          \ the declaration's universe parameters (borrowed)
  field: kd-name            \ the declaration's name (borrowed)
  field: kd-mode            \ the check's DefinitionSafety: 0 unsafe, 1 safe, 2 partial
  field: kd-own             \ the declaration whose own names the audit knows, or 0
  field: kd-at              \ definitions of a mutual one already begun
  field: kd-code            \ the call's exit code, should it refuse (lib/exit-code.fs)
  field: kd-rec-depth       \ the recursion depth that Lean's kernel was to keep to, or 0
  field: kd-lean-checks     \ true: Lean's code asked for the check
  field: kd-apart           \ true: the exception can be another than Lean's
  field: kd-bare            \ true: a name without a constant is the kernel's to refuse
  field: kd-asks            \ the Kernel.Environment (owned) to ask for the terms of the
                            \ kernel's refusal in, or 0 (bridge/ask.fs)
  field: kd-detail          \ why LeanForth did not check it, a String, or 0
  /slab +field kd-refused   \ the refusals so far: /refusal each
end-structure
lf-bridge set-current
begin-structure /refusal
  field: refusal-name       \ the declaration's Name (held)
  field: refusal-names      \ every Name it declares, that one first, a List (held)
  field: refusal-code       \ its exit code
  field: refusal-text       \ why, a String (held)
  field: refusal-checked    \ true: by Lean's rules, in a check that Lean asked for
end-structure
\ Lean's own kernel refuses it too: the declaration is wrong. Else the reason is
\ LeanForth's own (not supported, a limit, an import refused): the run may no longer be
\ Lean's.
: refusal-lean? ( a-addr -- flag )
  dup refusal-checked @ 0<> swap refusal-code @ exit-rejected = and ;
lf-bridge-private set-current
/kd context-record: kd
1 cells context-record: exported-view   \ true: the file sees its imports without their
                                        \ hidden parts (bridge/recheck.fs's pass 1)
: refusal-free ( a-addr -- )
  dup refusal-name held-go dup refusal-names held-go refusal-text held-go ;
lf-bridge set-current
: refusals ( -- n ) kd kd-refused slab-count ;
: refusal@ ( k -- a-addr ) kd kd-refused slab-at ;
: refusals-free ( -- )
  ['] refusal-free kd kd-refused slab-free-each ;
' refusals-free context-teardown
lf-bridge-private set-current
\ Lean's heartbeats are small allocations; our kernel makes up to 1.82 steps for each on
\ Mathlib's dearest theorems (KERNEL_SPEED.md, section 12). At 5 its default limit,
\ 200,000,000, gives default-fuel.
5 constant heartbeat-steps
: fuel-of ( hb -- fuel )
  dup 0= if drop default-fuel exit then
  max-n heartbeat-steps / umin heartbeat-steps * ;
: kenv+ ( -- kenv ) kd kd-kenv @ counted ;
: find+ ( name -- cinfo | 0 ) kd kd-kenv @ found-in ;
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
: counts? ( e params# -- flag ) swap const-levels list-length = ;
: given-exc ( e -- exc | 0 ) const-levels levels-exc ;
\ The declaration's own constant of that name, in the values (kd-own).
: own-of ( name val -- val | 0 ) tuck val-name name-eq 0= if drop 0 then ;
: own-in ( name list -- val | 0 )
  begin dup scalar? 0= while 2dup hd own-of ?dup if nip nip exit then tl repeat 2drop 0 ;
: own-val ( name -- val | 0 )
  kd kd-own @ ?dup 0= if drop 0 exit then
  dup decl-kind kind-mutual = if decl-defs own-in else decl-val own-of then ;
: own-use-exc ( e val -- exc | 0 )
  val-params list-length 2dup counts? if drop given-exc else count-exc then ;
\ infer_constant's bar: the mode's use of an unsafe or a partial constant.
: mode ( -- code ) kd kd-mode @ ;
: uses-unsafe ( -- c-addr u ) s" invalid declaration, it uses unsafe declaration '" ;
: uses-partial ( -- c-addr u )
  s" invalid declaration, safe declaration must not contain partial declaration '" ;
: bar-exc ( e cinfo -- exc | 0 )
  dup cinfo-shaped? 0= if 2drop 0 exit then
  dup cinfo-unsafe? mode 0<> and if drop const-name uses-unsafe quoting text-exc exit then
  cinfo-partial? mode 1 = and
  if const-name uses-partial quoting text-exc else drop 0 then ;
: sorry-name? ( name -- flag ) s" sorryAx" last-part? ;
\ A constant can be missing because LeanForth gave no verdict on its declaration: then
\ there is none on what uses it, and Lean's exception is told with that status and reason.
\ The same of the axiom that Lean's code puts in its place (addAsAxiom), which has its
\ name, and its type or one over sorryAx: refused itself when a `prelude` file lacks
\ that, or when the type has an unsafe constant.
: of-names? ( name names -- flag )   \ one of them, or the recursor of one
  over s" rec" last-part? if over name-pre over member? if 2drop true exit then then
  member? ;
: undecided-of? ( name k -- name flag )
  refusal@ {: r :}
  dup r refusal-names @ of-names?  r refusal-code @ exit-rejected <> and ;
: undecided-as ( name -- k true | false ) refusals ['] undecided-of? find-index ;
: undecided! ( s k -- )
  refusal@ refusal-code @ kd kd-code !  kd kd-detail held-go  kd kd-detail ! ;
: unchecked-text ( name -- s )
  s" it uses '" msg-new swap msg-name+ s" ', which LeanForth has not checked" msg+ ;
: stand-in-noted ( -- )   \ of the axiom being added, now refused
  kd kd-decl @ decl-kind kind-axiom <> if exit then
  kd kd-name @ undecided-as 0= if exit then
  s" Lean's stand-in for a declaration that LeanForth has not checked" msg-new
  swap undecided! ;
: missing-noted ( name -- )
  dup undecided-as if swap unchecked-text swap undecided! else
    sorry-name? if stand-in-noted then then ;
: unknown-name-exc ( name -- exc )
  dup missing-noted kenv+ swap counted kexc-unknown ;
: unknown-exc ( e -- exc ) const-name unknown-name-exc ;
\ A refused declaration can use such an axiom of Lean's: then the refusal can be the
\ axiom's fault, and there is no verdict on that declaration either.
: stands-in? ( name -- flag )
  dup undecided-as 0= if drop false exit then
  drop find+ dup if cinfo-kind kind-axiom = then ;
: user-told ( stand-in -- ) dup undecided-as drop swap unchecked-text swap undecided! ;
\ (With the declaration's own type the axiom has its universe parameters too, and a wrong
\ count of levels is wrong for both.)
: over-sorry? ( e -- flag )
  get-app-fn dup expr-kind k-const = if const-name sorry-name? else drop false then ;
: count-noted ( name cinfo -- )
  cinfo-val val-type over-sorry? 0= if drop exit then
  dup stands-in? if user-told else drop then ;
: found-exc ( e cinfo -- exc | 0 )
  2dup params# counts? 0= if
    over const-name over count-noted  params# count-exc exit then
  over swap bar-exc ?dup if stand-in-noted nip exit then given-exc ;
\ (Not one missing because LeanForth gave no verdict on its declaration.)
: left-bare? ( e -- flag )
  kd kd-bare @ if const-name undecided-as dup if nip then 0= else drop false then ;
\ (A type of the inductive block being added is known by its name alone.)
: const-exc ( e -- exc | 0 )
  dup const-name own-val ?dup if own-use-exc exit then
  dup const-name kd kd-types @ member? if drop 0 exit then
  dup const-name find+ ?dup if found-exc exit then
  dup left-bare? if drop 0 else unknown-exc then ;

\ ---- The walk of an expression: the first refusal, kept in walk-n.
: scan-step ( e w -- flag ) {: e w :}
  w walk-n @ if false exit then
  e expr-kind k-const = if e const-exc w walk-n ! false exit then
  e expr-kind k-sort = if e sort-level level-exc w walk-n ! false exit then true ;
: scan ( e -- exc | 0 ) ['] scan-step walked ;
: holes ( name e -- exc | 0 ) {: n e :}
  e has-mvar? if kenv+ n counted e counted kexc-mvars exit then
  e has-fvar? if kenv+ n counted e counted kexc-fvars exit then 0 ;
\ (Of a term of one node, or of its metavariables, Lean finds the same fault first.)
: one-node? ( e -- flag )
  peeled expr-kind  dup k-app k-let 1+ within  swap k-proj = or 0= ;
: apart! ( -- ) true kd kd-apart ! ;
: expr-audit ( e -- exc | 0 )
  kd kd-name @ over holes ?dup if nip exit then
  dup scan dup if swap one-node? 0= if apart! then else nip then ;

\ ---- A declaration of one Val.
: named! ( name -- ) kd kd-name ! ;
: declared-exc ( name -- exc ) kenv+ swap counted kexc-declared ;
: taken ( name -- exc | 0 ) dup find+ 0= if drop 0 exit then declared-exc ;
: declared ( -- exc | 0 ) kd kd-name @ taken ;
: params-audit ( -- exc | 0 ) kd kd-params @ repeated dup if repeated-exc then ;
: val-begun ( val -- ) dup val-name named! val-params kd kd-params ! ;
\ Lean checks the type before it looks at the value: whether it is one is known here of a
\ sort, and of a constant whose type is one; a theorem's is a constant of type Prop.
: is-sort? ( e -- flag ) peeled expr-kind k-sort = ;
: is-prop? ( e -- flag )
  peeled dup expr-kind k-sort = if sort-level zero? else drop false then ;
: type-of-const ( e -- type | 0 )
  peeled dup expr-kind k-const = if const-name find+ dup if cinfo-val val-type then
  else drop 0 then ;
: surely-type? ( e kind -- flag )
  kind-thm = if type-of-const dup if is-prop? then exit then
  dup is-sort? if drop true exit then  type-of-const dup if is-sort? then ;
: value-audit ( val kind -- exc | 0 )
  2dup swap val-type swap surely-type? {: right? :}
  val-value dup if expr-audit then  dup right? 0= and if apart! then ;
\ check_constant_val: the name, the universe parameters, the type.
: head-audit ( val -- exc | 0 )
  dup val-begun declared ?dup if nip exit then
  params-audit ?dup if nip exit then val-type expr-audit ;
\ A declaration given alone: checked as unsafe only when it is an unsafe
\ definition or axiom (environment.cpp 152-190, 211-223: an opaque and a
\ partial definition are checked as safe ones); an unsafe definition's
\ value may name the definition.
: lone-mode ( val kind -- code )
  dup kind-axiom = over kind-defn = or if val-safety 0= else 2drop false then
  if 0 else 1 then ;
: own-shown? ( kind -- flag ) kind-defn = mode 0= and ;
\ The declaration's own names: known to the audit from here on, and never sought among
\ the imported constants.
: own-names! ( names -- )
  kd kd-decl @ kd kd-own !  dup ks-own-names! kd kd-types held! ;
: lone-audit ( val kind -- exc | 0 ) {: v k :}
  v k lone-mode kd kd-mode ! v head-audit ?dup if exit then
  k own-shown? if 0 box v val-name counted swap list-cons own-names! then
  v k value-audit ;

\ ---- What the declaration needs: every constant its type and value use, checked before
\ it (bridge/session.fs's ks-need); the first that failed, in this call or an earlier one.
\ How a constant failed, and the exit code.
\ (Without a reason of the closure's; by the outcome. With no name to close, how+ drops
\ the quote.)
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
: uses-import ( -- s )   \ no culprit: a term of the declaration itself was refused
  cl-culprit ?dup if s" it uses the imported '" msg-new swap msg-name+
  else s" it holds a term of its own" msg-new then ;
: how+ ( s c-addr u -- s' ) cl-culprit 0= if 1 /string then msg+ ;
\ (Lean checks no imported constant over the view of a `module` file: a refusal by a check
\ there is a limit of LeanForth's, not the import's fault, but for `told?`. Where the
\ imports are assumed only their form is looked at, which is theirs, unless what is
\ wanting is a constant that the file does not see: a block's recursor can be one.)
: exported-text ( -- s )
  uses-import
  s" ', which LeanForth cannot check without the hidden parts of the imports" how+ ;
: need-text ( -- s )
  uses-import
  cl-reason ?dup if swap s" ': " how+ swap string-text msg+ exit then
  cl-outcome failed-how how+ ;
\ (That another constant of the name was checked is a reason of its own. So is an unsafe
\ or partial constant under a safe one: Lean's kernel lets no module have that, and the
\ module itself says which constant is one, so the import is at fault here too; and so is
\ an unsafe or partial constant whose own record is malformed. Asked of
\ an exported view alone: it looks the constant up in the Environment of the call.)
: told? ( -- flag )
  cl-reason 0<> cl-outcome outcome-unsupported = and cl-withheld? or ;
: unseen-culprit? ( -- flag ) cl-culprit dup if find+ 0= then ;
: unexplained? ( -- flag )
  exported-view @ 0= if false exit then
  ks-assumes? if unseen-culprit? else told? 0= then ;
: need ( -- s code )
  unexplained? if exported-text exit-undecided
  else need-text cl-outcome outcome>code then ;
lf-bridge set-current
: exported-view! ( flag -- ) exported-view ! ;
lf-bridge-private set-current
: unmet ( -- exc | 0 ) cl-ok? if 0 exit then need unchecked-exc cl-again ;
\ (One checked in Lean's mode unsafe or partial may use the imports that are so.)
: mode-need ( e -- ) mode 1 <> ks-need-for ;
: needs-exc ( val kind -- exc | 0 )
  over val-type mode-need  val-value ?dup if mode-need then  unmet ;

\ ---- An inductive block, before the kernel's run: for each type its name and its
\ recursor's, and its type; then the constructors, whose types may use the block's.
: ind-decl-types ( -- list ) kd kd-decl @ 2 ctor-get ;
: member-audit ( name type -- exc | 0 )
  swap named! declared ?dup if nip exit then expr-audit ;
: rec-taken ( name -- exc | 0 ) s" rec" name-dot dup taken swap dec ;
: type-audit ( ind-type -- exc | 0 )
  dup 0 ctor-get swap 1 ctor-get over swap member-audit ?dup if nip else rec-taken then ;
: ctor-audit ( ctor -- exc | 0 ) dup 0 ctor-get swap 1 ctor-get member-audit ;
: ctors-audit ( ind-type -- exc | 0 ) 2 ctor-get ['] ctor-audit list-first ;
: joined-exc ( c-addr u c-addr' u' -- exc ) {: a u b v :} a u msg-new b v msg+ text-exc ;
: empty-exc ( -- exc )
  s" invalid empty (mutual) inductive datatype declaration, "
  s" it must contain at least one inductive type." joined-exc ;
: too-many ( -- c-addr u )
  s" invalid inductive datatype, number of parameters is too big" ;
: form-audit ( decl -- exc | 0 )
  1 ctor-get scalar? if params-audit else too-many kexc-text then ;
: first-type ( -- name ) ind-decl-types hd 0 ctor-get ;
: members-audit ( -- exc | 0 )
  ind-decl-types ['] type-audit list-first ?dup if exit then
  ind-decl-types names-of kd kd-types !
  ind-decl-types ['] ctors-audit list-first ;
: block-mode ( decl -- code ) 3 cells ctor-get-uint8 if 0 else 1 then ;
: block-audit ( decl -- exc | 0 )
  dup block-mode kd kd-mode !
  dup 0 ctor-get kd kd-params !
  ind-decl-types scalar? if drop empty-exc exit then
  first-type named!  form-audit ?dup 0= if members-audit then ;

\ What a block needs: the constants of its types' types and its constructors', but for the
\ types themselves.
: member-need ( ind-type|ctor -- ) 1 ctor-get mode-need ;
: ctors-need ( ind-type -- ) 2 ctor-get ['] member-need list-each ;
: block-needs ( -- exc | 0 )
  kd kd-types @ ks-own-names!
  ind-decl-types ['] member-need list-each
  ind-decl-types ['] ctors-need list-each  unmet ;

\ ---- `init_quot` (ADR 0037 Q3): Eq as quot.cpp 19-44 asks for it, the four names, and
\ what Lean does not ask, whether that Eq is unsafe.
: quot-exc ( c-addr u -- exc )
  {: text u :} s" failed to initialize quot module, " text u joined-exc ;
\ Whether the constant's type is the one that xt ( level -- e ) makes of its own universe
\ parameter.
: typed-as? ( cinfo xt -- flag )
  {: c xt :}  c cinfo-val val-params hd counted level-mk-param xt execute
  dup c cinfo-val val-type expr-eqv 0<> swap dec ;
: one-ctor? ( cinfo -- flag ) cinfo-val ind-ctors list-length 1 = ;
: no-eq ( -- c-addr u ) s" environment does not have 'Eq' type" ;
\ What is wrong with that Eq, in Lean's order, or no text.
: eq-form ( cinfo -- c-addr u | 0 0 )
  dup cinfo-kind info-induct <> if drop no-eq exit then
  dup params# 1 <> if drop s" unexpected number of universe params at 'Eq' type" exit then
  dup one-ctor? 0= if drop s" unexpected number of constructors for 'Eq' type" exit then
  ['] eq-type typed-as? if 0 0 else s" 'Eq' has an expected type" then ;
: eq-form-exc ( cinfo -- exc | 0 ) eq-form dup if quot-exc else nip then ;
: unsafe-eq-exc ( -- exc )
  unsafe-eq-text msg-new exit-undecided unchecked-exc ;
\ (A constructor has its type's universe parameters. One of another number, which only
\ Lean code can put there, is not Eq's.)
: refl-exc ( name -- exc | 0 )
  dup find+ ?dup 0= if unknown-name-exc exit then nip
  dup params# 1 = if dup ['] eq-refl-type typed-as? else false then
  nip if 0 else s" unexpected type for 'Eq' type constructor" quot-exc then ;
: eq-exc ( cinfo -- exc | 0 )
  dup eq-form-exc ?dup if nip exit then cinfo-val ind-ctors hd refl-exc ;
: quot-taken-exc ( -- exc | 0 )
  0 4 0 do dup 0= if drop i quot-name taken then loop ;
\ (Then Eq is checked, as the kernel needs it.)
: quot-refusal ( -- exc | 0 )
  cl cl-eq @ dup find+ ?dup 0= if unknown-name-exc exit then nip
  dup cinfo-shaped? 0= if drop no-eq quot-exc exit then
  dup eq-exc ?dup if nip exit then  quot-taken-exc ?dup if nip exit then
  cinfo-unsafe? if unsafe-eq-exc else ks-need-eq unmet then ;

\ ---- Mutual definitions (add_mutual).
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
\ A List of the names of a List of definitions.
: vals-names ( list -- names ) [: val-name counted ;] mapped ;
: member-value ( val -- exc | 0 ) dup val-begun kind-defn value-audit ;
: mutual-audit ( list -- exc | 0 )
  dup scalar? if drop empty-text kexc-text exit then
  dup safety-of dup kd kd-mode ! 1 = if drop safe-text kexc-text exit then
  dup member-heads ?dup if nip exit then
  dup vals-names own-names! ['] member-value list-first ;
: member-needs ( val -- exc | 0 ) kind-defn needs-exc ;
\ The name a declaration is reported by: a block's first; Quot for the quotient (none
\ before the session is open).
: quot-reported ( -- name ) 0 quot-name dup 0= if drop 0 box then ;
: block-name ( list -- name | 0 )
  dup scalar? if drop 0 box else hd 0 ctor-get then ;
: decl-name ( decl -- name )
  dup scalar? if drop quot-reported exit then dup decl-kind case
    kind-mutual of decl-defs dup scalar? if drop 0 box else hd val-name then endof
    kind-induct of 2 ctor-get block-name endof
    drop decl-val val-name 0 endcase ;
\ Every name it declares, a new List: a block's types, each with its constructors.
: type-names+ ( a type -- a' )
  swap over named-first array-push swap
  2 ctor-get [: ( a ctor -- a' ) named-first array-push ;] list-each ;
: block-names ( types -- names )
  mk-empty-array swap ['] type-names+ list-each array-to-list ;
: decl-names ( decl -- names )
  dup scalar? if drop quot-names exit then
  dup decl-kind kind-mutual = if decl-defs vals-names exit then
  dup decl-kind kind-induct = if 2 ctor-get block-names exit then
  decl-name counted 0 box list-cons ;

\ ---- The kernel's verdict as Lean's exception.
\ Lean's heading of the rule each diagnostic code reports (type_checker.cpp's
\ and environment.cpp's exceptions), a table of
\ core/diagnostics.fs (diag-table).
diag-table   \ rules
  lf-diag-type-expected s" type expected" lf-diag-entry,
  lf-diag-block-not-sort s" type expected" lf-diag-entry,
  lf-diag-domain-type s" type expected" lf-diag-entry,
  lf-diag-body-type s" type expected" lf-diag-entry,
  lf-diag-function-expected s" function expected" lf-diag-entry,
  lf-diag-invalid-proj s" invalid projection" lf-diag-entry,
  lf-diag-argument-apart s" application type mismatch" lf-diag-entry,
  lf-diag-value-apart s" declaration type mismatch" lf-diag-entry,
  lf-diag-let-value-apart s" declaration type mismatch" lf-diag-entry,
  lf-diag-level-count s" incorrect number of universe levels" lf-diag-entry,
  lf-diag-not-defeq s" type mismatch" lf-diag-entry,
  lf-diag-undeclared-param undefined-text lf-diag-entry,
  lf-diag-duplicate-param s" duplicate universe level parameter" lf-diag-entry,
diag-table-end constant rules
: rule-msg ( code -- s )
  rules lf-diag-entry-in lf-diag-entry-name msg-new ;
: ruled? ( code -- flag ) rules lf-diag-entry-in lf-diag-entry-code lf-diag-none <> ;
\ A code that is no rule of Lean's here (an unknown constant, after the audit found each
\ one in Lean's map): a refusal of LeanForth's own.
: own-exc ( -- exc )
  s" LeanForth's kernel refused it (" msg-new ks-code lf-diag-name msg+ s" )" msg+
  exit-rejected unchecked-exc ;
: loose-text ( -- c-addr u )
  s" type checker does not support loose bound variables, "
  s" replace them with free variables before invoking it" ;
: loose-exc ( -- exc ) loose-text joined-exc ;
: not-prop-exc ( -- exc )
  kd kd-decl @ decl-val kenv+ swap dup val-name counted swap val-type counted
  kexc-not-prop ;

\ ---- What the kernel says of an inductive block, in the sentences of inductive.cpp.
\ Sentences without a part.
diag-table   \ block-rules
  lf-diag-param-binders
  s" invalid inductive datatype declaration, incorrect number of parameters"
  lf-diag-entry,
  lf-diag-param-count
  s" number of parameters mismatch in inductive datatype declaration" lf-diag-entry,
  lf-diag-mutual-params
  s" parameters of all inductive datatypes must match" lf-diag-entry,
  lf-diag-universe-mismatch
  s" mutually inductive types must live in the same universe" lf-diag-entry,
  lf-diag-ctor-param
  s" LeanForth: a constructor does not match inductive datatypes parameters'"
  lf-diag-entry,
  lf-diag-nested-local
  s" LeanForth: nested inductive datatypes parameters cannot contain local variables"
  lf-diag-entry,
  lf-diag-nested-shape
  s" invalid nested inductive datatype, ill-formed declaration" lf-diag-entry,
diag-table-end constant block-rules
\ The name of the k-th of the declaration's ConstantInfos.
: own-name ( k -- name ) kd kd-run @ swap array-uget-borrowed info-name ;
\ The member the diagnostic's first number gives (a constructor; a type stands for a
\ nested occurrence's constructor, whose name is the kernel's own), its second an
\ argument from 0.
: of-member ( c-addr u -- s ) ks-numbers drop own-name -rot quoting ;
: own-types# ( -- n ) ind-decl-types list-length ;
: noted-arg ( -- s )
  ks-numbers 1+ swap dup own-types# < {: k nested? :}
  nested? if s" LeanForth: arg #" else s" arg #" then msg-new swap msg-u+ s"  of " msg+
  nested? if s" a nested occurrence's constructor" msg+ exit then
  s" '" msg+ k own-name msg-name+ s" '" msg+ ;
: arg-of ( c-addr u -- exc ) noted-arg -rot msg+ text-exc ;
: non-positive-exc ( -- exc )
  s"  has a non positive occurrence of the datatypes being declared" arg-of ;
: non-valid-exc ( -- exc )
  s"  contains a non valid occurrence of the datatypes being declared" arg-of ;
\ The kernel gives the occurrence's node, not its name: known when the block has one type.
: nonuniform-exc ( -- exc )
  own-types# 1 = if s" invalid occurrence of datatype '" named s"  " msg+
  else s" LeanForth: invalid occurrence of a datatype " msg-new then
  s" being declared: it must be applied to the parameters and universe levels " msg+
  s" of the mutual declaration" msg+ text-exc ;
: return-exc ( -- exc ) s" invalid return type for '" of-member text-exc ;
: duplicate-exc ( -- exc ) s" duplicate constructor name '" of-member text-exc ;
: too-big-exc ( -- exc )
  s" LeanForth: the universe level of a field of '" of-member
  s"  is too big for the corresponding inductive datatype" msg+ text-exc ;
: reserved-exc ( -- exc )
  s" invalid declaration '" named s" , it uses the reserved prefix '_nested'" msg+
  text-exc ;
\ The words of the codes whose sentence names a part, by the code.
: no-exc ( -- 0 ) 0 ;
lf-diag-non-valid 1+ ' no-exc xt-table: named-rules
' non-positive-exc lf-diag-non-positive named-rules xt-table!
' non-valid-exc lf-diag-non-valid named-rules xt-table!
' nonuniform-exc lf-diag-nonuniform named-rules xt-table!
' return-exc lf-diag-return-type named-rules xt-table!
' duplicate-exc lf-diag-duplicate-ctor named-rules xt-table!
' too-big-exc lf-diag-universe-too-big named-rules xt-table!
' reserved-exc lf-diag-reserved-prefix named-rules xt-table!
\ The first name two of the declaration's own members share.
: again? ( k -- flag )   \ a member before the k-th has its name
  dup [: ( k j -- k flag ) own-name over own-name name= ;] find-index
  if drop true else false then ;
: shared-name ( -- name | 0 )
  0 kd kd-run @ array-size ['] again? find-index if own-name else 0 then ;
: block-exc ( code -- exc | 0 )
  dup lf-diag-already-declared = over lf-diag-block-shape = or
  if drop shared-name dup if declared-exc then exit then
  dup named-rules xt-table@ execute ?dup if nip exit then
  block-rules lf-diag-entry-in lf-diag-entry-name dup if kexc-text else 2drop 0 then ;

\ Of a rule with an exception or a sentence of its own.
: own-text-exc ( code -- exc | 0 )
  case lf-diag-not-proposition of not-prop-exc endof
    lf-diag-out-of-scope of loose-exc endof
    block-exc 0 endcase ;
\ The terms that Lean's exception has are asked for afterwards, of a declaration alone.
: asks! ( -- )
  kd kd-decl @ decl-kind simple-kind?  kd kd-lean-checks @ and
  if kenv+ kd kd-asks ! then ;
\ Lean's unknownConstant, for a constant that the kernel looked for and the Environment of
\ the call lacks.
: unseen-exc ( -- exc | 0 )
  ks-code lf-diag-unknown-constant <> if 0 exit then
  ks-numbers drop lean-name dup find+ if dec 0 else kenv+ swap kexc-unknown then ;
: named-exc ( -- exc | 0 ) ks-code own-text-exc ?dup 0= if unseen-exc then ;
: refused-exc ( -- exc )
  named-exc ?dup if exit then
  ks-code ruled? 0= if own-exc exit then
  apart!  asks!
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
  outcome-full <> if 0 exit then
  ks-roomless ?dup if exit-limit unchecked-exc else kexc-memory then ;
: limited ( outcome -- exc | 0 ) limit-exc dup if exit-limit kd kd-code ! then ;
\ Two constants of one name in the session, a library slot's and the file's.
: clash-exc ( name -- exc )
  ks-other-met  s" LeanForth has checked the constant '" msg-new swap msg-name+
  s" ' of another environment that the file's code used, and the file has another" msg+
  exit-undecided unchecked-exc ;
\ One that the declaration or question reached, and the Environment of the call lacks.
: stray-text ( name -- s )   \ name consumed
  ks-other-met  dup s" LeanForth's kernel used the constant '" quoting swap dec
  s"  of another environment that the file's code used, and this one lacks it, or has"
  msg+ s"  another" msg+ ;
: other-env-exc ( -- exc | 0 )
  ks-clash ?dup if clash-exc exit then
  ks-strayed dup if stray-text exit-undecided unchecked-exc then ;
\ how ( e -- x | 0 ) asked of each of the declaration's terms, until one gives an x.
: member-first ( how ind-type|ctor -- how x | how 0 ) 1 ctor-get over execute ;
: type-first ( how ind-type -- how x | how 0 )
  tuck member-first dup if rot drop exit then
  drop swap 2 ctor-get ['] member-first list-first ;
: def-first ( how val -- how x | how 0 ) kind-defn val-first ;
: decl-first ( how -- x | 0 )
  kd kd-decl @ dup decl-kind {: d k :}
  k kind-induct = if ind-decl-types ['] type-first list-first nip exit then
  k kind-mutual = if d decl-defs ['] def-first list-first nip exit then
  k kind-quot = if drop 0 else d decl-val k val-first nip then ;
\ The kernel's refusal alone can rest on a stand-in: what the audit finds, but for a count
\ of levels, is so whatever that constant is. (ask.fs takes it back when the two types of
\ the refusal show that it does not.)
: stand-in-of ( e -- name | 0 ) ['] stands-in? const-first ;
: user-noted ( -- ) ['] stand-in-of decl-first ?dup if user-told then ;
: verdict-exc ( outcome -- exc )
  other-env-exc ?dup if nip exit then
  ks-slot 0< if no-verdict exit then
  dup outcome-rejected = over outcome-invalid = or
  if drop refused-exc user-noted else undecided-exc then ;
: outcome-exc ( outcome -- exc )
  ks-broken? if drop broken-exc exit then
  dup limited ?dup if nip exit then verdict-exc ;
\ A THROW of the data, return or locals stack's overflow is Lean's deep recursion.
: deep? ( code -- flag ) dup -3 = over -5 = or swap -2058 = or ;

\ ---- The refusals, kept for the command's report (cli/elab.fs): a refusal that
\ Lean's own code goes on after is still one.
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
    /refusal kd kd-refused slab-open ?room then
  kd kd-refused slab-claim-one ?room ;
: refusal-named! ( refusal -- ) {: r :}
  kd kd-decl @ decl-name counted r refusal-name !
  kd kd-decl @ decl-names r refusal-names ! ;
: kept-refusal ( exc -- exc )
  refusal+ {: r :}  r refusal-named!  kd kd-code @ r refusal-code !
  kd kd-detail @ 0= kd kd-lean-checks @ and r refusal-checked !
  kd kd-detail @ ?dup 0= if dup exc-reason then r refusal-text !  0 kd kd-detail ! ;
\ The last one, told as resting on a stand-in, does not: exc is Lean's refusal after all.
: rejected-after-all ( exc -- )
  refusals 1- refusal@ {: r :}
  exit-rejected r refusal-code !  true r refusal-checked !
  r refusal-text held-go  exc-reason r refusal-text ! ;

\ ---- The add, on the call's Kernel.Environment: (kenv' true) or (exc false).
: cancelled? ( opt -- flag )
  dup scalar? if drop false exit then 0 ctor-get 0 box token-set? 0<> ;
: give-back ( -- )
  ks-leave kd kd-kenv held-go kd kd-run held-go kd kd-types held-go ib-free ;
: failed ( exc -- exc false ) give-back false ;

\ The kernel's step: the declaration's ConstantInfos, all accepted or none.
: run-new ( -- ) kd kd-run held-go mk-empty-array kd kd-run ! ;
: own+ ( val kind -- ) cinfo-new kd kd-run held+ ;
: own-vals ( array kind -- ) swap [: ( kind val -- kind ) over own+ ;] array-each drop ;
: ran ( -- outcome ) kd kd-run @ kd kd-fuel @ ks-run ;
\ Whom the ConstantInfos of a step that was not refused are shown to (an Array, borrowed),
\ in the task that adds them: cli/warm-marks.fs.
defer step-shown ( infos -- )  ' drop is step-shown
\ Each of them into Lean's map, by put ( kenv -- kenv' ).
: accepted ( put -- kenv' true )
  kd kd-run @ step-shown  kd kd-kenv @ 0 kd kd-kenv !  swap execute  give-back true ;
\ (Lean's map takes what passed the relaxed check too.)
: stood? ( outcome -- flag ) ok? ks-relaxed? or ;
: judged-by ( outcome put -- r flag )
  over stood? if nip accepted else drop outcome-exc failed then ;
: judged ( outcome -- r flag ) ['] ks-insert judged-by ;
: decl-vk ( decl -- val kind ) dup decl-val swap decl-kind ;
\ Lean's checks, then what it needs, then the kernel's.
: simple ( decl -- r flag )
  dup decl-vk lone-audit ?dup if nip failed exit then
  dup decl-vk needs-exc ?dup if nip failed exit then run-new decl-vk own+ ran judged ;

\ A mutual declaration, refused by the kernel under its first definition's name.
: mutual-needs ( list -- exc | 0 )
  kd kd-decl @ decl-name named! ['] member-needs list-first ;
: mutual ( list -- r flag )
  dup mutual-audit ?dup if nip failed exit then
  dup mutual-needs ?dup if nip failed exit then
  run-new [: kind-defn own+ ;] list-each
  kd kd-run @ kd kd-fuel @ ks-run-mutual judged ;

\ ---- An inductive block: its recursors built (inductive.fs), then the kernel's run over
\ all its members. The kernel is asked first, without the recursors, for the one fact the
\ builder cannot know, and for Lean's own error when the builder stops.
: block-run ( recs? -- outcome )
  run-new ib-types info-induct own-vals ib-ctors info-ctor own-vals
  if ib-recs info-rec own-vals then ran ;
\ (An unsafe block must hold its recursors: without them that is the kernel's last word,
\ after all else of it was found right.)
: without-recs ( -- outcome )
  false block-run  ks-code lf-diag-recursors-missing = if drop outcome-ok then ;
: asked-large ( types ctors -- large? )
  2drop without-recs dup ok? if drop ks-large? exit then
  kd kd-asked ! ask-refused throw ;
: gap-exc ( -- exc )
  s" its recursors were not built: '" msg-new ib-at msg-name+ s" ' " msg+
  ib-stopped execute msg+ exit-undecided unchecked-exc ;
\ A block the builder stopped at: refused by the kernel, or a gap of LeanForth's.
\ (with mdata among a constructor's binders the kernel counts more fields than Lean).
: gap? ( outcome -- flag )
  ok? ks-code lf-diag-invalid-constructor = ib-stopped why-marked = and or ;
: unbuilt ( outcome -- r flag )
  dup gap? if drop gap-exc else outcome-exc then failed ;
: warned-exc ( -- exc )
  s" its counts or flags differ from those LeanForth's kernel computed" msg-new
  exit-fault unchecked-exc ;
\ The recursors' names, looked up in Lean's environment last, as Lean does: a nested
\ type's (T.rec_1) are known only now (T.rec is audited before). Asked when the kernel
\ accepts, or finds a name declared: it sees only the visible constants.
: recs-taken ( -- exc | 0 ) ib-recs [: ( val -- exc | 0 ) val-name taken ;] array-first ;
: names-last? ( outcome -- flag ) stood? ks-code lf-diag-already-declared = or ;
\ The order in which Lean's kernel adds a block: all types, all constructors, all
\ recursors; but with nested types (inductive.cpp:1290-1314) each type with its
\ constructors and its recursor, then the nested types'. It shows in a module file, where
\ two names of the block share a node of Lean's map (as in Grind/Arith/Cutsat/Types).
: recs-from ( -- i ) own-types# ib-ctors array-size + ;
: ctors-of# ( k -- n ) ib-types swap array-uget-borrowed ind-ctors list-length ;
: type-put ( kenv c k -- kenv' c' )   \ c: its first constructor's index in the step
  dup ctors-of# {: c k n :}  k 1 ks-puts  c n ks-puts  recs-from k + 1 ks-puts  c n + ;
: nested-put ( kenv -- kenv' )
  ks-keep  own-types# dup 0 ?do i type-put loop drop
  recs-from own-types# +  ib-recs array-size own-types# - ks-puts ;
: block-put ( kenv -- kenv' )
  ib-recs array-size own-types# > if nested-put else ks-insert then ;
: block-judged ( outcome -- r flag ) ['] block-put judged-by ;
: built ( built? -- r flag )
  0= if without-recs unbuilt exit then
  true block-run
  dup names-last? if recs-taken ?dup if nip failed exit then then
  dup stood? if ks-warned? if drop warned-exc failed exit then then block-judged ;
: block-refusal ( decl -- exc | 0 )   \ before the kernel is asked
  block-audit ?dup if exit then  first-type named! block-needs ;
: block ( decl -- r flag )
  dup block-refusal ?dup if nip failed exit then
  ['] find+ ['] asked-large ['] ib-build catch
  dup ask-refused = if 2drop 2drop kd kd-asked @ outcome-exc failed exit then
  throw built ;

: unopened ( outcome -- exc false )
  ks-broken? if drop broken-exc else
    dup limited ?dup if nip else no-verdict then then failed ;
: call-start ( kenv decl fuel -- )
  ks-unjudged
  kd kd-fuel ! dup kd kd-decl ! decl-name named! kd kd-kenv ! 0 box kd kd-types !
  exit-rejected kd kd-code ! 0 kd kd-detail ! 1 kd kd-mode ! 0 kd kd-own ! 0 kd kd-at !
  0 kd kd-apart ! 0 kd kd-asks !  false kd kd-bare ! ;
: interrupted ( -- exc false ) exit-limit kd kd-code ! kexc-interrupted failed ;
\ The quotient's four constants, all or none, and the flag set; nothing when it is.
: given-back ( -- kenv ) kd kd-kenv @ 0 kd kd-kenv !  give-back ;
: quot-run ( -- outcome )
  kd kd-run held-go  quot-infos kd kd-run !  kd kd-run @ kd kd-fuel @ ks-run-quot ;
: quotient ( -- r flag )
  0 quot-name named!  kenv+ quot-init? if given-back true exit then
  quot-refusal ?dup if failed exit then
  quot-run judged  dup if swap quot-init! swap then ;
: added ( decl -- r flag )
  dup decl-kind simple-kind? if simple exit then
  dup decl-kind kind-mutual = if decl-defs mutual exit then
  decl-kind kind-induct = if kd kd-decl @ block else quotient then ;
\ ---- Which view of its imports an Environment shows: told by its header, that is by what
\ was imported for it, not by the file's text.
lf-bridge set-current
\ Lean.EnvironmentHeader, or 0 for an object that is no Kernel.Environment.
: kenv-header ( kenv -- header | 0 )
  dup scalar? if drop 0 exit then  dup ctor-num-objs 6 = if 5 ctor-get else drop 0 then ;
\ The map of its imports' constants (Environment.constants.map1), or 0: one object in
\ every Environment that Lean makes of another by adding to it.
: imports-of ( kenv -- map | 0 )
  dup kenv-header 0= if drop 0 exit then
  0 ctor-get dup object? if 0 ctor-get then ;
\ The kernel environment that the file imported, or 0 when Lean's front end imported none
\ (borrowed: the Environment lives as long as the run). toKernelEnv does not wait here,
\ also inside unswitched: the import leaves the field `checked` its default, a finished
\ task.
: file-kenv ( -- kenv | 0 )
  runtime-first-marked dup if counted to-kernel-env dup dec then ;
lf-bridge-private set-current
7 cells 4 + constant is-module   \ EnvironmentHeader.isModule, after the trust level
lf-bridge set-current
: header-module? ( header -- flag ) is-module ctor-get-uint8 0<> ;
: header-imports ( header -- a ) 1 ctor-get ;
: header-regions ( header -- a ) 2 ctor-get ;
: header-modules ( header -- a ) 3 ctor-get ;
: header-datas ( header -- a ) 6 ctor-get ;
: header-whole ( header -- a ) 5 ctor-get ;   \ importAllModules
lf-bridge-private set-current
\ (importAllModules is all of modules when every import was read whole; Lean code that
\ imports the parts itself can leave isModule false.)
: parts-hidden? ( kenv -- flag )
  kenv-header dup 0= if exit then
  dup header-module?  over header-whole array-size rot header-modules array-size < or ;
: hidden-exc ( -- exc )
  s" its imports were read without their hidden parts, in a file without the header"
  msg-new s"  `module`" msg+ exit-undecided unchecked-exc ;
\ No slot made over a view whose header says so is ever reported. Every slot of the add
\ path comes of entered, which refuses the view unless exported-view is on. Only pass 1
\ of a file with a `module` header turns that on, and cli/elab.fs reports such a file
\ when recheck.fs has closed pass 1's session, or not at all. (File code that reaches
\ Lean's private parts can forge the header. A hidden theorem is then an axiom like one
\ the file declares: what rests on it is reported NOT PROVED, by its name.)
: entered ( decl -- r flag )
  kd kd-kenv @ parts-hidden? exported-view @ 0= and
  if drop hidden-exc failed exit then
  kd kd-kenv @ ks-enter dup ok? if drop added else nip unopened then ;
: kadd ( kenv decl fuel cancel -- r flag )
  {: cancel :} call-start  cancel cancelled? if interrupted exit then
  kd kd-decl @ entered ;
\ The add, a THROW of the stacks' overflow (the audit's and the writer's walks recurse; kd
\ holds what is owned until `accepted` puts it into Lean's map, which does not recurse) as
\ deepRecursion: the constants met and not written then failed too.
: closure-stopped ( -- )
  kss-open? if
    s" its walk recursed too deep" msg-new outcome-full cl-refuse cl-again then ;
: thrown ( code -- exc false )
  dup deep? 0= if throw then drop closure-stopped
  exit-limit kd kd-code ! kexc-deep failed ;
\ Lean's own exception for a refusal when that can be found, else a note that it is
\ another; and a note of what an add lacks that was taken (bridge/ask.fs, loaded later).
defer add-settled ( r flag -- r' flag )
' noop is add-settled
: tried ( kenv decl fuel cancel rec lean-checks? -- r flag )
  kd kd-lean-checks !  kd kd-rec-depth !
  [: ['] kadd during-own ;] catch ?dup if nip nip nip nip thrown then
  dup 0= if swap kept-refusal swap then  add-settled ;
\ No other task runs from the first write of kd to its last read (BRIDGE.md).
: guarded ( kenv decl fuel cancel rec lean-checks? -- r flag ) ['] tried unswitched ;
: as-except ( r flag -- except ) if except-ok else except-error then ;
\ The add on an Environment, by its kernel environment.
: elab-guarded ( env decl fuel cancel rec lean-checks? -- r )
  {: env decl fuel cancel rec lean? :}
  env counted to-kernel-env decl fuel cancel rec lean? guarded
  if env swap decl counted update-base except-ok else env dec except-error then ;

\ Lean's heartbeats give the check's fuel.
: check-args ( hb rec decl cancel -- decl fuel cancel rec )
  {: hb rec decl cancel :} decl hb fuel-of cancel rec ;
lf-rt set-current
: add-decl ( kenv hb rec decl cancel -- r )
  check-args true guarded as-except ;
: elab-add-decl ( env hb rec decl cancel -- r ) check-args true elab-guarded ;
: add-decl-without-checking ( kenv decl -- r )
  default-fuel 0 box 0 false guarded as-except ;
: elab-add-decl-without-checking ( env decl -- r )
  default-fuel 0 box 0 false elab-guarded ;
bridge-close
base !
