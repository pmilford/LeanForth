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
\ an unsafe or partial declaration, a constant LeanForth's kernel did not
\ check (one the environment has but the session did not insert), a quotient
\ declaration, and every mutual block (Lean's own messages for an empty one,
\ a safe one and mixed safety; unsafe and partial ones are not supported).
\ An inductive block's types, then its constructors, are audited in the same
\ way; inductive.fs then builds its recursors, and the run checks the types,
\ constructors and recursors together: all of them are inserted, in that
\ order, or none. Then the kernel's run: a theorem whose type is not a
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
\ State: one context record, kd (the call's Kernel.Environment, the visible
\ ConstantInfos, the run's, and the declaration's name and parameters, which
\ the audit's walk callbacks read there rather than in the walk record:
\ walk-new's record has no room for them); one call at a time in a context.
\ The kernel's run is not per context: ks-run drives check-run.fs's
\ module-level records (ck-state, ck-stage, ck-feeding-record,
\ ck-worker-feed, ck-snap, ck-out, ck-import and ck-line), which every add
\ writes, so adds run one at a time in the process (session.fs; a plan row
\ moves them into a context record before tasks or workers add).
\ rules, block-rules and named-rules are tables laid down while loading, read
\ only after.

base @ decimal
require ./replace.fs
require ./kexc.fs
require ./session.fs
require ./inductive.fs

bridge-open
import: to-kernel-env Lean.Environment.toKernelEnv
import: update-base _private.Lean.Environment.0.Lean.Environment.updateBaseAfterKernelAdd
\ Not by its C name, lean_io_cancel_token_is_set: that is isSetExport, which takes the
\ token owned. The Lean function takes ( tk world -- u8 ), the token borrowed.
import: token-set? IO.CancelToken.isSet
lf-bridge-private set-current
-4137 constant ask-refused   \ THROW code: the kernel refused the block ib-build asked of
begin-structure /kd
  field: kd-kenv            \ the call's Kernel.Environment (owned while it runs)
  field: kd-visible         \ its visible ConstantInfos, an Array (owned while it runs)
  field: kd-run             \ those of the kernel's run: the visible, then the own (owned)
  field: kd-decl            \ the declaration (borrowed)
  field: kd-fuel            \ each check's fuel
  field: kd-params          \ the declaration's universe parameters (borrowed)
  field: kd-name            \ the declaration's name, or a member's (borrowed)
  field: kd-types           \ a block's types, known to its constructors, a List of names
  field: kd-asked           \ the outcome of the run ib-build asked for
end-structure
/kd context-record: kd
100000000 constant default-fuel
: fuel-of ( hb -- fuel ) ?dup 0= if default-fuel then ;
: kenv+ ( -- kenv ) kd kd-kenv @ counted ;
: find+ ( name -- cinfo | 0 ) kenv+ swap counted environment-find option-held ;
: text-exc ( s -- exc ) kexc-other ;
\ The text c-addr u with the declaration's name: "... 'n'" .
: named ( c-addr u -- s ) msg-new kd kd-name @ msg-name+ s" '" msg+ ;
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
: count-exc ( e cinfo -- exc )
  over const-name s" incorrect number of universe levels parameters for '" msg-new
  swap msg-name+
  s" ', #" msg+ swap params# msg-u+ s"  expected, #" msg+
  swap const-levels list-length msg-u+ s"  provided" msg+ text-exc ;
: unchecked-exc ( name -- exc )
  s" LeanForth: the constant '" msg-new swap msg-name+
  s" ' was not checked by LeanForth's kernel" msg+ text-exc ;
: counts? ( e cinfo -- flag ) params# swap const-levels list-length = ;
: unknown-exc ( e -- exc ) const-name kenv+ swap counted kexc-unknown ;
: const-exc ( e -- exc | 0 )
  dup const-name kd kd-types @ member? if drop 0 exit then
  dup const-name find+ ?dup 0= if unknown-exc exit then
  dup ks-inserted? 0= if drop const-name unchecked-exc exit then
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
: named! ( name -- ) kd kd-name ! ;
: declared-exc ( name -- exc ) kenv+ swap counted kexc-declared ;
: taken ( name -- exc | 0 ) dup find+ 0= if drop 0 exit then declared-exc ;
: declared ( -- exc | 0 ) kd kd-name @ taken ;
: params-audit ( -- exc | 0 ) kd kd-params @ repeated dup if repeated-exc then ;
: unsafe-exc ( code -- exc )
  if s" LeanForth: partial declarations are not supported yet: '"
  else s" LeanForth: unsafe declarations are not supported yet: '" then named text-exc ;
: ?unsafe ( code -- exc | 0 ) dup 1 = if drop 0 else unsafe-exc then ;
: terms-audit ( val kind -- exc | 0 )
  over val-type expr-audit ?dup if nip nip exit then
  val-value ?dup if expr-audit else 0 then ;
: audit ( val kind -- exc | 0 ) {: v k :}
  v val-name named! v val-params kd kd-params ! declared ?dup if exit then
  params-audit ?dup if exit then
  v k val-safety ?unsafe ?dup if exit then v k terms-audit ;

\ ---- An inductive block, before the kernel's run: for each type its name and its
\ recursor's, and its type; then the constructors, whose types may use the block's.
: ind-decl-types ( -- list ) kd kd-decl @ 2 ctor-get ;
: member-audit ( name type -- exc | 0 )
  swap named! declared ?dup if nip exit then expr-audit ;
: rec-taken ( name -- exc | 0 ) counted s" rec" msg-new name-mk-str dup taken swap dec ;
: type-audit ( ind-type -- exc | 0 )
  dup 0 ctor-get swap 1 ctor-get over swap member-audit ?dup if nip else rec-taken then ;
: ctor-audit ( ctor -- exc | 0 ) dup 0 ctor-get swap 1 ctor-get member-audit ;
: ctors-audit ( ind-type -- exc | 0 ) 2 ctor-get ['] ctor-audit list-first ;
: joined-exc ( c-addr u c-addr' u' -- exc ) 2>r msg-new 2r> msg+ text-exc ;
: empty-exc ( -- exc )
  s" invalid empty (mutual) inductive datatype declaration, "
  s" it must contain at least one inductive type." joined-exc ;
: too-many ( -- c-addr u )
  s" invalid inductive datatype, number of parameters is too big" ;
: form-audit ( decl -- exc | 0 )
  dup 3 cells ctor-get-uint8 if drop 0 unsafe-exc exit then
  1 ctor-get scalar? if params-audit else too-many kexc-text then ;
: first-type ( -- name ) ind-decl-types hd 0 ctor-get ;
: members-audit ( -- exc | 0 )
  ind-decl-types ['] type-audit list-first ?dup if exit then
  ind-decl-types names-of kd kd-types !
  ind-decl-types ['] ctors-audit list-first ;
: block-audit ( decl -- exc | 0 )
  dup 0 ctor-get kd kd-params !
  ind-decl-types scalar? if drop empty-exc exit then
  first-type named!  form-audit ?dup 0= if members-audit then ;

\ ---- Mutual blocks and quotients (never to the kernel in this slice).
: other-safety? ( code list -- flag )
  [: ( code val -- code flag ) kind-defn val-safety over <> ;] list-first nip ;
: safety-of ( list -- code ) hd kind-defn val-safety ;
: empty-text ( -- c-addr u ) s" invalid empty mutual definition" ;
: safe-text ( -- c-addr u )
  s" invalid mutual definition, declaration is not tagged as unsafe/partial" ;
: mixed-text ( -- c-addr u )
  s" invalid mutual definition, declarations must have the same safety annotation" ;
: unsafe-mutual ( -- c-addr u )
  s" LeanForth: unsafe and partial mutual definitions are not supported yet" ;
: mutual-text ( list -- c-addr u )
  dup scalar? if drop empty-text exit then dup safety-of 1 = if drop safe-text exit then
  dup safety-of swap other-safety? if mixed-text else unsafe-mutual then ;
: other-kind ( -- c-addr u )
  s" LeanForth: quotient declarations are not supported yet" ;
: kind-exc ( decl -- exc )
  dup decl-kind kind-mutual = if decl-defs mutual-text else drop other-kind then
  kexc-text ;

\ ---- The kernel's verdict as Lean's exception.
\ Lean's heading of the rule each diagnostic code reports (type_checker.cpp's
\ and environment.cpp's exceptions), in core/diagnostics.fs's catalogue
\ layout; the last entry, lf-diag-none, has no text and stands for every
\ other code.
create rules
  lf-diag-type-expected s" type expected" lf-diag-entry,
  lf-diag-block-not-sort s" type expected" lf-diag-entry,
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
: loose-exc ( -- exc ) loose-text joined-exc ;
: not-prop-exc ( -- exc )
  kd kd-decl @ decl-val kenv+ swap dup val-name counted swap val-type counted
  kexc-not-prop ;

\ ---- What the kernel says of an inductive block, in the sentences of inductive.cpp.
\ Sentences without a part; the last, lf-diag-none, has no text.
create block-rules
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
  lf-diag-none 0 0 lf-diag-entry,
\ The run's ConstantInfos, and the name of the k-th of the declaration's own.
: run@ ( slot -- cinfo ) kd kd-run @ swap array-uget-borrowed ;
: visible# ( -- n ) kd kd-visible @ array-size ;
: own-name ( k -- name ) visible# + run@ cinfo-name ;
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
: shared-name ( -- name | 0 )
  kd kd-run @ array-size visible# ?do i run@ cinfo-name
    i visible# ?do dup i run@ cinfo-name name= if unloop unloop exit then loop drop
  loop 0 ;
: block-exc ( code -- exc | 0 )
  dup lf-diag-already-declared = over lf-diag-block-shape = or
  if drop shared-name dup if declared-exc then exit then
  dup named-rules xt-table@ execute ?dup if nip exit then
  block-rules lf-diag-entry-in lf-diag-entry-name dup if kexc-text else 2drop 0 then ;

: refused-exc ( -- exc )
  ks-code lf-diag-not-proposition = if not-prop-exc exit then
  ks-code lf-diag-out-of-scope = if loose-exc exit then
  ks-code block-exc ?dup if exit then
  ks-code rule-msg s"  in declaration '" msg+ kd kd-name @ msg-name+ s" '" msg+ text-exc ;
: no-verdict ( outcome -- exc )
  s" LeanForth: the kernel's run of '" named s"  ended without a verdict: " msg+
  swap outcome-text msg+ text-exc ;
\ The visible constant whose re-check failed: the failed slot's, else (a stage refused
\ before its slots) the first that names a constant out of view (one replaced by an
\ object the session did not insert), its own universe parameters declared.
: out-of-view? ( cinfo -- flag )
  dup obj-tag swap 0 ctor-get dup val-params kd kd-params ! swap terms-audit
  dup if dec true then ;
: culprit ( -- cinfo | 0 )
  ks-slot 0< 0= if ks-slot run@ exit then
  kd kd-visible @ ['] out-of-view? array-index dup 0< if drop 0 else run@ then ;
: seen-text ( outcome cinfo -- s )
  cinfo-name s" LeanForth: the kernel's re-check of the visible constant '" msg-new
  swap msg-name+ s" ' failed: " msg+ swap outcome-text msg+ ;
: seen-exc ( outcome cinfo -- exc )
  seen-text s" ; '" msg+ kd kd-name @ msg-name+ s" ' is not added" msg+ text-exc ;
: unowned ( outcome -- exc ) culprit ?dup 0= if no-verdict exit then seen-exc ;
: undecided-exc ( -- exc )
  s" LeanForth: LeanForth's kernel gave no verdict on '" named text-exc ;
: limit-exc ( outcome -- exc | 0 )
  dup outcome-exhausted = if drop kexc-timeout exit then
  outcome-full = if kexc-memory else 0 then ;
: outcome-exc ( outcome -- exc )
  dup limit-exc ?dup if nip exit then ks-own? 0= if unowned exit then
  dup outcome-rejected = swap outcome-invalid = or
  if refused-exc else undecided-exc then ;
\ A THROW of the data or return stack's overflow is Lean's deep recursion.
: deep? ( code -- flag ) dup -3 = swap -5 = or ;

\ ---- The add, on the call's Kernel.Environment: (kenv' true) or (exc false).
: cancelled? ( opt -- flag )
  dup scalar? if drop false exit then 0 ctor-get 0 box token-set? 0<> ;
: release ( -- )
  kd kd-visible held-go kd kd-run held-go kd kd-types held-go ib-free ;
: failed ( exc -- exc false ) release kd kd-kenv @ dec false ;

\ The kernel's run: the visible ConstantInfos, then the declaration's own.
: run-new ( -- ) kd kd-run held-go  kd kd-visible @ counted kd kd-run ! ;
: own+ ( val kind -- ) cinfo-new kd kd-run held+ ;
: own-vals ( array kind -- ) swap [: ( kind val -- kind ) over own+ ;] array-each drop ;
: ran ( -- outcome )
  kd kd-run @ dup array-size visible# - kd kd-fuel @ ks-run ;
\ Every ConstantInfo of a run the kernel accepted, into Lean's map in the run's order.
: accepted ( -- kenv' true )
  kd kd-kenv @ kd kd-run @ array-size visible# ?do i run@ ks-insert loop
  release true ;
: judged ( outcome -- r flag ) dup ok? if drop accepted else outcome-exc failed then ;
: decl-vk ( decl -- val kind ) dup decl-val swap decl-kind ;
: simple ( decl -- r flag )
  dup decl-vk audit ?dup if nip failed exit then run-new decl-vk own+ ran judged ;

\ ---- An inductive block: its recursors built (inductive.fs), then the kernel's run over
\ all its members. The kernel is asked first, without the recursors, for the one fact the
\ builder cannot know, and for Lean's own error when the builder stops.
: block-run ( recs? -- outcome )
  run-new ib-types info-induct own-vals ib-ctors info-ctor own-vals
  if ib-recs info-rec own-vals then ran ;
: asked-large ( types ctors -- large? )
  2drop false block-run dup ok? if drop ks-large? exit then
  kd kd-asked ! ask-refused throw ;
: gap-exc ( -- exc )
  s" LeanForth: the recursors of '" named s"  were not built: '" msg+
  ib-at msg-name+ s" ' " msg+
  ib-stopped execute msg+ text-exc ;
\ A block the builder stopped at: refused by the kernel, or a gap of LeanForth's.
\ (with mdata among a constructor's binders the kernel counts more fields than Lean).
: gap? ( outcome -- flag )
  ok? ks-code lf-diag-invalid-constructor = ib-stopped why-marked = and or ;
: unbuilt ( outcome -- r flag )
  dup gap? if drop gap-exc else outcome-exc then failed ;
: warned-exc ( -- exc )
  s" LeanForth: the counts or flags of '" named
  s"  differ from those LeanForth's kernel computed" msg+ text-exc ;
\ The recursors' names, looked up in Lean's environment last, as Lean does: a nested
\ type's (T.rec_1) are known only now (T.rec is audited before). Asked when the kernel
\ accepts, or finds a name declared: it sees only the visible constants.
: recs-taken ( -- exc | 0 ) ib-recs [: ( val -- exc | 0 ) val-name taken ;] array-first ;
: names-last? ( outcome -- flag ) ok? ks-code lf-diag-already-declared = or ;
: built ( built? -- r flag )
  0= if false block-run unbuilt exit then
  true block-run
  dup names-last? if recs-taken ?dup if nip failed exit then then
  dup ok? if ks-warned? if drop warned-exc failed exit then then judged ;
: block ( decl -- r flag )
  dup block-audit ?dup if nip failed exit then  first-type named!
  ['] find+ ['] asked-large ['] ib-build catch
  dup ask-refused = if 2drop 2drop kd kd-asked @ outcome-exc failed exit then
  throw built ;

: started ( kenv decl fuel -- )
  kd kd-fuel ! kd kd-decl ! kd kd-kenv !
  0 kd kd-visible ! 0 kd kd-run ! 0 box kd kd-types ! ;
: by-kind ( decl -- r flag )
  dup decl-kind simple-kind? if simple exit then
  dup decl-kind kind-induct = if block else kind-exc failed then ;
: kadd ( kenv decl fuel cancel -- r flag )
  {: cancel :} started  cancel cancelled? if kexc-interrupted failed exit then
  kd kd-kenv @ ks-visible kd kd-visible !  kd kd-decl @ by-kind ;
\ The add, a THROW of the stacks' overflow (the audit's walks and the kernel recurse;
\ kd holds what is owned until ks-insert, which does not recurse) as deepRecursion.
: thrown ( code -- exc false )
  dup deep? 0= if throw then drop kexc-deep failed ;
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
