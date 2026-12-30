\ The second check of a file with a `module` header (translation route slice K3;
\ docs/development/BRIDGE.md, "A file with a module header"). Lean gives such a file its
\ imports without their proofs and hidden bodies: a theorem looks like an axiom. While the
\ file is elaborated the kernel checks over that view (bridge/add-decl.fs: pass 1), for
\ Lean's code only. When it is done, this module closes that session and has every
\ declaration of the finished file checked once more in a fresh one, over the real
\ constants of the imports (pass 2). Only pass 2's slots are verdicts, and no slot of
\ pass 1 lives on. On the trust boundary in one point: which constant a name means.
\
\ A name, by who owns it.
\   - In a declaration of the file: a constant of the file when the slot of pass 1 rested
\     on that very object (then its slot of pass 2, which must be accepted); a constant
\     that Lean code put into the file's map without the kernel is refused; any other name
\     is an import's. It must mean what it meant in pass 1: the final Environment has the
\     very object that the Environment of that moment had. (File code can add a
\     constant, or take another Environment, for one declaration, and go back.)
\   - In an import's constant, always an import's: never the file's.
\   - An import's constant that the file sees is the one in the private part of exactly
\     the module that Lean's environment names (const2ModIdx), or, of equal theorems in
\     several modules, of the one whose object the environment has. It must be what the
\     file saw: the same object, or a theorem or a hidden body shown as an axiom, of equal
\     type and universe parameters; else the parts differ, and it is refused as malformed.
\   - One that the file does not see is found by its name in all the private parts: those
\     Lean has read, and those of every module they import that Lean left out, read once.
\     These are read before any import's constant is taken (sole?): it can be another of
\     that name there that an import means.
\ Two constants of one name: two equal theorems (module-parts.fs's same-theorem?) are one.
\ When the file has one that an import it does not see has too, the file's is checked
\ apart from the import's and what rests on it, and the import's stands for the name in
\ the rest of the file. Any other two are refused as not supported, both modules named.
\ The file, and what its names mean, are read from a source: this module's, from the slots
\ of pass 1 and Lean's final Environment; or the one of units-check.fs, from what another
\ process handed over (ADR 0025). The check is the same.
\ An unsafe or partial declaration of the file is checked in Lean's relaxed mode in both
\ passes and never accepted; so is an import that is one, when such a declaration needs it
\ (ADR 0027).
\
\ Words (lf-bridge):
\   exported-pass ( flag -- )  true: pass 1 begins, for a file with a `module` header,
\       and recheck will follow. Its imports are taken as Lean takes them: assumed, and a
\       constant that the file does not see is a name (session.fs's ks-assumes!). It reads
\       the modules only before it refuses an unsafe or partial constant under a safe
\       import, which can mean another of that name. False: another file, or pass 1
\       is over
\   lone-pass ( -- )  the same pass when no second check will follow (--trust-imports):
\       the imports are checked over the exported view. A refusal of one is LeanForth's
\       limit (exported-view!), but for a safe constant over an unsafe or partial one; a
\       constant that only an import's body names is an axiom, unsafe when it is unsafe or
\       partial; and a name that two modules have is refused, as recheck does
\   named-pass ( -- )  pass 1 of a file without that header whose declarations are handed
\       over (units.fs), when what its names meant is asked for later. Another process
\       checks them, imports and all, so here every import is assumed, whole
\   recheck ( env kenv -- outcome )  pass 2 for the final Environment env and its
\       Kernel.Environment kenv (borrowed until recheck-free): each declaration of the
\       file that kenv holds and each `example`, in the order pass 1 accepted them, a
\       block whole, with what an example rests on. Not ok when it could not begin:
\       recheck-why ( -- s | 0 ) says why. Each refusal is one of add-decl.fs's
\       (refusal@), never as one of Lean's; the slots are the session's (ks-each).
\   recheck-over ( env kenv source -- outcome )  the same with another source (/source),
\       which may do without the environments (0)
\   recheck-units ( env kenv -- )  only the units made, for bridge/units.fs
\   recheck-refused? ( cinfo -- flag )  pass 2 refused this constant of the file
\   imports-paired ( env kenv -- outcome )  for a file without the header, after its run:
\       the modules of the final environments (borrowed until recheck-free) with the data
\       that Lean read; not ok when the two do not pair
\   module-holds? ( name cinfo -- flag )  then: the import cinfo is the constant of that
\       name in the module that Lean's environment names for it, or an equal one
\   recheck-hidden# ( -- n )  the constants of the imports checked, hidden from the file
\   recheck-free ( -- )  the session closed, then all that the check holds let go
\   example? ( name -- flag )  the name of an `example`: _example, in a namespace after it
\
\ Example (cli/elab.fs):  env kenv recheck ok? if ... then
\
\ State: one context record, rv, module-parts.fs's index and the session's; one check at a
\ time in a context.

base @ decimal
require ../rt/tasks.fs
require ../lib/slab.fs
require ../lib/marks.fs
require ../lib/find.fs
require ./module-parts.fs
require ./add-decl.fs
require ./ahead.fs

bridge-open
import: module-index Lean.Environment.getModuleIdxFor?
import: module-file Lean.findOLean
import: error-text IO.Error.toString
lf-bridge-private set-current
\ A unit: the ConstantInfos of one step of pass 1.
begin-structure /unit
  field: unit-cinfos        \ a Lean Array (owned): one, or a block's in their order
  field: unit-uses          \ the numbers of the units it names, a List of them, boxed
  field: unit-mutual        \ true: a mutual declaration's definitions
  field: unit-wanted        \ true: it is checked again
  field: unit-outcome       \ -1 not checked yet, ok, or how it was refused
  field: unit-twin          \ 0, or an import has its name too: twin-stands, twin-other
end-structure
\ A source: the xts of what the check asks for.
begin-structure /source
  field: source-units       \ ( -- outcome )  the units made, the imports' index too
  field: source-real        \ ( name -- cinfo | 0 )  the constant an import's name has,
                            \ or a refusal
  field: source-seen        \ ( name -- cinfo | 0 )  the constant the file sees by a name
  field: source-home        \ ( name -- number | -1 )  the module of an import it sees
  field: source-mine        \ ( name -- flag )  a name of the unit being checked is no
                            \ import's: the file's own, or refused
  field: source-needs       \ ( -- )  what the unit being checked needs, checked
  field: source-twin        \ ( cinfo -- u )  what an import of the same name is to it
  field: source-run         \ ( -- outcome )  the kernel's check of the unit
  field: source-opened      \ ( -- outcome )  the kernel's session for the real constants
                            \ open, before anything is asked of it
  field: source-main        \ ( number -- md )  the data of a module's main part
end-structure
1 constant twin-stands     \ an equal theorem, which stands for the name in the file
2 constant twin-other      \ another constant: not supported
begin-structure /rv
  field: rv-source          \ the /source of this check
  field: rv-env  field: rv-kenv   \ the final environments (borrowed), or 0
  /slab +field rv-units
  /memo +field rv-homes     \ a ConstantInfo of the file -> its unit's number
  /memo +field rv-real      \ an import's name -> its real ConstantInfo
  /memo +field rv-clashes   \ a name of two modules' -> the second's number (number-put!)
  field: rv-hidden          \ the constants found that the file cannot see, an Array
  field: rv-now             \ the number of the unit being checked
  field: rv-rest            \ true: the modules Lean left out were read
  field: rv-unread          \ why one of them could not be, a String, or 0
  field: rv-why             \ why the check could not begin, a String, or 0
  field: rv-paired          \ true: the modules were paired
  /slab +field rv-believed  \ by slot: true for a hidden proof or body (believed.fs)
  /slab +field rv-reached   \ by unit: true when the unit being checked rests on it
  /marks +field rv-over     \ the slots that rest on the twin of the unit
end-structure
/rv context-record: rv
/memo context-record: meant \ a name that a declaration of the file uses -> the constant
                            \ that pass 1's Environment had; for two of them, a scalar
: units# ( -- n ) rv rv-units slab-count ;
: unit@ ( k -- a-addr ) rv rv-units slab-at ;
: now ( -- a-addr ) rv rv-now @ unit@ ;
: unit-free ( a-addr -- ) dup unit-cinfos held-go unit-uses held-go ;
: units-free ( -- ) ['] unit-free rv rv-units slab-free-each ;
: stores-free ( -- )
  units-free  rv rv-homes memo-free  rv rv-real nmap-free  rv rv-clashes nmap-free
  rv rv-reached slab-free  rv rv-over marks-free  rv rv-believed slab-free ;
: pass-free ( -- )   \ all but what the names meant in pass 1, and the modules read
  0 0 0 ks-over!  stores-free  rv rv-hidden held-go
  rv rv-unread held-go  rv rv-why held-go
  rv /rv erase ;
: source ( a-addr -- a-addr' ) rv rv-source @ + ;   \ the xt's place, by its offset
lf-bridge set-current
\ (The modules' memory last: the session counts down the constants it holds as it closes.)
: recheck-free ( -- ) ks-close pass-free meant nmap-free mp-free ;
' recheck-free context-teardown
: recheck-why ( -- s | 0 ) rv rv-why @ ;

\ ---- Names.
: example? ( name -- flag ) s" _example" last-part? ;
lf-bridge-private set-current
\ The module of an import's constant that Lean's environment names, or -1.
: home ( name -- number | -1 ) 0 source-home source perform ;
\ (Lean code can write any number there: one that is no module's names none.)
: module-number ( nat -- number | -1 )
  dup scalar? 0= if drop -1 exit then
  unbox  dup rv rv-kenv @ kenv-header header-modules array-size u< 0= if drop -1 then ;
: env-home ( name -- number | -1 )
  rv rv-env @ swap module-index option-held ?dup if module-number else -1 then ;
\ The constant the file sees under a name, its own or an import's.
: seen ( name -- cinfo | 0 ) 0 source-seen source perform ;
: env-seen ( name -- cinfo | 0 )
  counted rv rv-kenv @ counted swap environment-find option-held ;

\ ---- Refusals of a name (closure.fs's; the closure names the constant).
: clashing ( name -- 0 )
  dup rv rv-clashes number-in clash-text outcome-unsupported cl-refuse 0 ;
: clash! ( name number -- ) swap rv rv-clashes number-put! ;
: own-clash-text ( name -- s )
  dup two-of s" this file and in " msg+ swap mp-home in-module ;
: own-clashing ( name -- 0 ) own-clash-text outcome-unsupported cl-refuse 0 ;

\ ---- An import's constant, by its name.
\ The object at address x, when that module has it under that name in either part.
: object-in ( x name number -- cinfo | 0 ) {: x n m :}
  n m mp-find-in if dup x = if exit then drop then
  n m 0 source-main source perform shown-in dup x <> if drop 0 then ;
\ Of equal theorems in several modules Lean's environment has the last that it read, but
\ names the module of the first (finalizeImport, Environment.lean 2338-2345). The one that
\ it has is the file's, so the module that holds it is asked: the one named, the one
\ mp-find finds, else any that may be asked (the last can keep its own from the file).
: held-in? ( x name number -- flag )
  dup 0< if 3drop false exit then  dup mp-sees? if object-in 0<> else 3drop false then ;
: held-by? ( x name number -- x name flag ) {: m :} 2dup m held-in? ;
: holder-among ( x name -- number | -1 )
  mp-modules ['] held-by? find-index 0= if -1 then nip ;
: holder ( x name number -- number | -1 ) {: x n m :}
  x n m held-in? if m exit then
  x n n mp-home held-in? if n mp-home else x n holder-among then ;
\ (Most names are in one module, which is then the one found.)
: real-module ( name number -- number' ) {: n m :}
  n mp-home m = if m exit then  n seen n m holder dup 0< if drop m then ;
: seen-one ( name number -- cinfo | 0 ) over swap real-module {: n m :}
  n m mp-find-in 0= if n m mp-name@ part-lacks exit then
  n seen over agrees? if exit then drop n m mp-name@ parts-differ ;
: hidden+ ( cinfo -- cinfo ) dup counted rv rv-hidden held+ ;
\ (What refuses the reading is LeanForth's limit, and stands for each name. It is apart
\ from what the closure refused before, which is no reason of the modules'.)
: unread-kept ( -- ) cl-ok? 0= if cl-reason counted rv rv-unread ! then ;
\ (After a throw half way the index lacks some, and every name is refused.)
: rest-stopped ( -- )
  s" the modules that Lean left out were not read to the end" msg-new rv rv-unread ! ;
: rest-read ( -- )   \ once, and not after modules that could not be read
  rv rv-rest @ rv rv-unread @ or if exit then  true rv rv-rest !
  [: [: mp-rest mp-index unread-kept ;] cl-quietly ;] catch
  ?dup if rest-stopped throw then ;
: unread-refused ( -- 0 ) rv rv-unread @ counted outcome-unsupported cl-refuse 0 ;
\ The one rule for a name that means an import's constant (ADR 0024 R7): the modules that
\ Lean left out are read before it is taken, since the one meant can be in one of them.
\ False, refused: two modules have the name, or one could not be read. No import is at
\ fault then.
: clash? ( name -- flag ) rv rv-clashes nmap-has? ;
: sole? ( name -- flag )
  rest-read  dup clash? if clashing exit then
  drop rv rv-unread @ if unread-refused else true then ;
: hidden-one ( name -- cinfo | 0 ) mp-found dup if hidden+ then ;
: sees? ( name number -- flag ) 0< if drop false else seen 0<> then ;
: found-real ( name -- cinfo | 0 )
  dup home {: n m :} n m sees? if n m seen-one else n hidden-one then ;
: real-new ( name -- cinfo | 0 )
  dup sole? if dup found-real else 0 then
  dup if tuck counted swap rv rv-real nmap! else nip then ;
: real ( name -- cinfo | 0 ) dup rv rv-real nmap@ if nip else real-new then ;

\ ---- The modules Lean has read, paired with its regions by their order: the parts of
\ each module that has data (Environment.lean 2372), three for a `module`, else one.
: header ( -- header ) rv rv-kenv @ kenv-header ;
: regions ( -- a ) header header-regions ;
: modules ( -- a ) header header-modules ;
: module-datas ( -- a ) header header-datas ;
: root-at ( k -- md | 0 )
  regions array-size over u> if regions swap array-uget-borrowed 1 ctor-get
    dup md-shaped? if exit then then drop 0 ;
: has-data? ( module -- flag ) 1 cells 1+ ctor-get-uint8 0<> ;
: module-name ( module -- name ) 0 ctor-get 0 ctor-get ;
\ The private part of a module whose main part is region r, and the region after its
\ parts; 0 when Lean's own data of the module are of neither.
: last-part ( r data -- r' md | 0 ) {: r data :}
  r root-at dup 0= if exit then {: main :}
  main module? if r 2 + else r then dup root-at {: md :}
  data main = data md = or md 0<> and if 1+ md else drop 0 then ;
: pair ( r k -- r' true | false ) {: k :}
  modules k array-uget-borrowed dup has-data? 0= if drop 0 0 mp-known true exit then
  swap module-datas k array-uget-borrowed last-part
  dup if rot module-name swap mp-known true else nip then ;
: paired ( -- outcome )
  header 0= if outcome-invalid exit then
  0 modules array-size 0 ?do i pair 0= if unloop outcome-invalid exit then loop
  drop  true rv rv-paired !  outcome-ok ;

\ ---- The imports of a file without the header: each is what its module holds, or not.
\ (Of two equal theorems in two modules Lean keeps one, and names the other's module.)
: held-as? ( cinfo real -- flag )
  2dup one-constant? if 2drop true else same-theorem? then ;
lf-bridge set-current
: module-holds? ( name cinfo -- flag )
  >r dup home dup mp-modules u< if mp-find-in else 2drop false then
  r> swap if held-as? else drop false then ;
lf-bridge-private set-current

\ ---- An import's file, when Lean left the module out.
: file-of ( mod -- s | 0 )
  counted 0 box module-file dup io-result-is-ok if io-result-take-value exit then
  io-result-get-error counted error-text invalid 0 ;

\ ---- The lone pass: a body that the file sees may use a constant it does not see. Lean's
\ kernel never asks for that one; LeanForth's checks the body, so it gets it as an axiom,
\ as the file sees every hidden proof. The one kind of proof that the file does see, a
\ private theorem's (backward.privateInPublic), may need a hidden body: that theorem is an
\ axiom here too.
: unpaired-text ( -- s )
  s" the modules of the final environment and their files do not pair" msg-new ;
: index-filled ( -- )
  ['] file-of ['] 2drop ['] clash! mp-start
  paired ok? if mp-index else unpaired-text invalid then ;
\ (Of the file's own imports, whoever asks first: a declaration, or a question over an
\ Environment that the file's code made.)
\ What throws half way leaves nothing: who asks next begins anew. Modules that do not pair
\ leave none either, and the reason.
: parts-made ( -- )
  mk-empty-array rv rv-hidden !
  file-kenv ?dup 0= if ks ks-kenv @ then rv rv-kenv !
  [: index-filled unread-kept  rv rv-paired @ 0= if mp-free then ;] cl-quietly ;
: parts-gone ( -- ) rv rv-hidden held-go  false rv rv-paired !  mp-free ;
: parts-ready ( -- )   \ once
  rv rv-hidden @ if exit then
  ['] parts-made catch ?dup if parts-gone throw then ;
: shown-axiom ( name cinfo -- cinfo' ) as-axiom tuck swap rv rv-real nmap! ;
\ Whether it refuses a name by the rule of sole?: asked for each, but not again for one
\ that is known and may be used, as the file's own are. One about to be refused as unsafe
\ or partial under a safe import is asked for in any case: it can be of two modules, or of
\ the file and of one, and the import mean the other.
: one-meant? ( name cinfo|0 -- flag )   \ false: refused, as sole? does
  over sole? 0= if 2drop false exit then
  dup if ks-inserted? then if dup mp-found if own-clashing exit then then  drop true ;
: known-usable? ( cinfo|0 -- flag ) dup if dup cl-known? swap may-use? and then ;
: barred? ( name cinfo|0 -- flag )
  dup known-usable? if 2drop false else parts-ready one-meant? 0= then ;
: unless-barred ( name cinfo -- name cinfo|0 ) 2dup barred? if drop dup blame 0 then ;
: shown-hidden ( name -- cinfo | 0 )
  parts-ready  dup dup mp-found barred? if drop 0 exit then
  dup hidden-one dup if shown-axiom else nip then ;
\ (A theorem of the file itself is known: it was checked as it was added.)
: private-proof? ( name cinfo -- flag )
  dup thm? swap cl-known? 0= and if private? else drop false then ;
\ (A declaration of the file can name it: the refusal is then about that name.)
: shown-seen ( name cinfo -- cinfo' | 0 )
  unless-barred dup 0= if nip exit then
  2dup private-proof? if shown-axiom else nip then ;
: shown-finds ( name -- cinfo | 0 )
  dup rv rv-real nmap@ if nip exit then
  dup kenv-finds ?dup if shown-seen else shown-hidden then ;
\ What each name of a declaration of the file means, noted while it is checked.
: met+ ( cinfo name -- ) {: c n :}
  n meant nmap@ if c = if exit then 1 box else c counted then n meant nmap! ;
: met-mine? ( name -- flag )
  dup listed-own? if drop true exit then
  dup kenv-finds ?dup if swap met+ else drop then false ;
lf-bridge set-current
: named-pass ( -- ) 0 0 ['] met-mine? ks-over!  true ks-assumes! ;
: exported-finds ( name -- cinfo | 0 )   \ (the modules are read for that refusal alone)
  dup kenv-finds dup if dup may-use? 0= if unless-barred then then nip ;
: exported-pass ( flag -- )
  dup exported-view!
  dup if ['] exported-finds 0 ['] met-mine? else 0 0 0 then ks-over!  ks-assumes! ;
: lone-pass ( -- ) true exported-view!  ['] shown-finds 0 ['] met-mine? ks-over! ;
lf-bridge-private set-current

\ ---- The names of the unit being checked that are the file's own.
: has-name? ( name unit -- flag ) unit-cinfos @ ['] named-one array-first nip 0<> ;
: used-one ( name box -- name unit | name 0 )
  unbox unit@ 2dup has-name? 0= if drop 0 then ;
: own-unit ( name -- unit | 0 )
  dup now has-name? if drop now exit then
  now unit-uses @ ['] used-one list-first nip ;
: refused? ( unit -- flag ) unit-outcome @ dup -1 <> swap ok? 0= and ;
: uses-refused ( name unit -- )
  >r s" it uses " about s" , which was refused" msg+ r> unit-outcome @ cl-refuse ;
\ (A twin's name is passed on to the imports, where its constant is.)
: own-passed ( name unit -- flag )
  dup unit-twin @ twin-stands = if 2drop false exit then
  dup refused? if uses-refused else 2drop then true ;
: smuggled ( name -- )
  s" it uses " about s" , which Lean code put into the environment without the kernel"
  msg+ outcome-unsupported cl-refuse ;
\ (Of an import that the file sees, another object: it can be equal, of an environment
\ that Lean code of the file made for itself.)
: foreign-meant ( name -- )
  s" it uses " about s" , which was not this file's import when it was elaborated" msg+
  outcome-unsupported cl-refuse ;
: changed-meant ( name -- ) changed-text outcome-unsupported cl-refuse ;
: other-meant ( name -- ) dup home 0< if changed-meant else foreign-meant then ;
\ (Every name asked for here was met in pass 1: one that was not is refused.)
: as-met? ( name -- flag ) dup meant nmap@ if swap seen = else drop false then ;
: env-mine? ( name -- flag )
  dup own-unit ?dup if own-passed exit then
  dup home 0< over seen 0<> and if smuggled true exit then
  dup as-met? if drop false else other-meant true then ;

\ ---- The units, from the slots of pass 1: a step's ConstantInfos, the units they use.
: number-of ( cinfo -- k | -1 ) 0 rv rv-homes memo@ 0= if -1 then ;
\ Whether slot d is a definition of a mutual declaration (ADR 0023 R9).
: mutual? ( d -- flag )
  lf-input-decl lf-idecl-group ?dup if lf-grp-mutual lf-more-field 0<> else false then ;
: unit-new ( mutual? -- )
  rv rv-units slab-claim-one ?room {: u :}
  u unit-mutual !  mk-empty-array u unit-cinfos !  0 box u unit-uses !
  false u unit-wanted !  -1 u unit-outcome !  0 u unit-twin ! ;
: newest ( -- unit ) units# 1- unit@ ;
: uses? ( k -- flag )
  box newest unit-uses @ [: ( x y -- x flag ) over = ;] list-first nip 0<> ;
: use+ ( k -- )
  dup units# 1- = over uses? or if drop exit then
  box newest unit-uses dup >r @ list-cons r> ! ;
: slot-use ( d -- )
  ks-owner ?dup if number-of dup 0< if drop else use+ then then ;
: homed ( cinfo -- ) units# 1- swap 0 rv rv-homes memo! ?room ;   \ of the newest unit
\ (The kernel records no use for a type that it builds itself: a constant of the quotient
\ uses those before it, which have the slots before its own.)
: quot-uses ( d cinfo -- )
  dup cinfo-kind info-quot <> if 2drop exit then
  cinfo-val quot-kind over swap - ?do i slot-use loop ;
: unit+ ( d cinfo -- )
  over lf-env-first-of 2 pick = if over mutual? unit-new then
  dup counted newest unit-cinfos held+  dup homed over swap quot-uses  ['] slot-use ks-deps ;

\ An example is in no final environment, so whether the file still has one that was added
\ is not seen there. It has, but in a process that ran an earlier text of the file too
\ (cli/warm-marks.fs).
defer example-stays? ( cinfo -- flag )
:noname ( cinfo -- true ) drop true ; is example-stays?
\ Wanted: the units the final environment holds, the examples, and what those use.
: kept? ( unit -- flag )
  unit-cinfos @ 0 array-uget-borrowed
  rv rv-kenv @ over ks-finds? if drop true exit then
  dup info-name example? if example-stays? else drop false then ;
: want ( box -- ) true swap unbox unit@ unit-wanted ! ;
: want-uses ( unit -- )
  dup kept? if true over unit-wanted ! then
  dup unit-wanted @ if unit-uses @ ['] want list-each else drop then ;
: units-new ( -- )
  /unit rv rv-units slab-open ?room
  1 1 rv rv-homes memo-init ?room ;
: units-made ( -- )
  units-new
  lf-env-view drop ['] unit+ ks-each
  units# 0 ?do units# 1- i - unit@ want-uses loop ;

\ ---- The twins: a name of the file's that an import it cannot see has too.
: env-twin ( cinfo -- u )
  dup info-name mp-find 0= if drop 0 exit then
  same-theorem? if twin-stands else twin-other then ;
: twin! ( unit -- )
  0 over unit-cinfos @ [: ( u cinfo -- u' ) 0 source-twin source perform max ;]
  array-each swap unit-twin ! ;
: twins-found ( -- ) ['] twin! rv rv-units slab-each ;

\ ---- The imports' constants the units need, all of them before the first unit is
\ checked. (The session asked for Quot as it opened, so the modules that Lean left out are
\ read by now, and every twin is found.)
: term-needs ( cinfo -- )
  dup cinfo-kind info-rec = if drop exit then
  dup left-out? {: marked? :}  dup cinfo-val dup val-type marked? ks-need-for
  swap cinfo-kind val-value ?dup if marked? ks-need-for then ;
: now! ( k -- ) rv rv-now ! ;
: now-cinfo ( -- cinfo ) now unit-cinfos @ 0 array-uget-borrowed ;
: env-needs ( -- )
  now-cinfo cinfo-kind info-quot = if ks-need-eq then
  now unit-cinfos @ ['] term-needs array-each ;
: now-needs ( -- ) 0 source-needs source perform ;
: library-needs ( -- )
  units# 0 ?do i unit@ unit-wanted @ if i now! now-needs cl-again then loop ;
: env-opened ( -- outcome ) rv rv-kenv @ ks-enter ;
: session-opened ( -- outcome ) 0 source-opened source perform ;
: imports-checked ( -- ) twins-found ['] library-needs ahead-over ;

\ ---- The slots a unit is checked over: every library slot, and those of the units it
\ rests on (one still without an owner is the unit's own). For a unit with a twin, the
\ library slots that do not rest on the twin.
: reached ( k -- a-addr ) rv rv-reached slab-at ;
: reach-uses ( k -- )
  unit@ unit-uses @ [: ( box -- ) true swap unbox reached ! ;] list-each ;
: stands? ( unit -- flag ) unit-twin @ twin-stands = ;
: reach-from ( k -- )
  dup reached @ 0= if drop exit then
  dup unit@ stands? if false swap reached ! else reach-uses then ;
: reach-now ( -- )
  units# rv rv-reached cells-zeroed  rv rv-now @ dup reach-uses
  0 swap ?do i reach-from -1 +loop ;
: over-twin? ( d -- flag ) rv rv-over mark-on? ;
: rests-over? ( d -- flag )
  false swap [: ( flag d -- flag' ) over-twin? or ;] ks-deps ;
\ (By its name: the slot can be another object's that is the very same theorem.)
: library-named? ( name d -- flag )
  dup ks-library? if ks-owner else drop 0 then
  dup if info-name name-eq 0<> else nip then ;
\ (mark-on? checks no slot number: it is asked only of slots that there were when the
\ pass began. This walk meets no other; visible-now? asks it of the library's slots alone,
\ which do not grow while a unit is checked; so does believed-reached# of cli/elab.fs.)
: mark-over ( name -- )
  lf-input-count rv rv-over marks-start ?room
  [: ( name d -- name )
    2dup library-named? over rests-over? or if rv rv-over mark-on else drop then ;]
  ks-slots-each drop ;
: unit-reached? ( cinfo -- flag ) number-of dup 0< if drop false else reached @ then ;
: visible-now? ( d -- flag )
  dup ks-library? if now stands? if over-twin? 0= else drop true then exit then
  ks-owner unit-reached? ;

\ ---- A unit's check.
: now-name ( -- name ) now-cinfo info-name ;
: name+ ( a cinfo -- a' )
  dup cinfo-kind info-rec = if drop else info-name counted array-push then ;
: now-names ( -- names )   \ but for the recursors', which no file declares
  mk-empty-array now unit-cinfos @ ['] name+ array-each array-to-list ;
\ Refused, for the reason s (consumed): never a refusal of Lean's.
: refuse-now ( s outcome -- )
  dup now unit-outcome !  refusal+ {: r :}
  outcome>code r refusal-code !  r refusal-text !  false r refusal-checked !
  now-name counted r refusal-name !  now-names r refusal-names ! ;
: twin-text ( -- s )
  now-name own-clash-text ;
\ (A reason that says itself what is used stands alone, however deep it was met.)
: says-use? ( -- flag ) cl-reason dup if string-text s" it uses '" string-prefix? then ;
: wrong-import? ( -- flag ) cl-reason 0= cl-outcome outcome-rejected = and ;
\ (The user's own Lean takes the file: the fault is not in it.)
: import-text ( -- s )
  need-text  wrong-import? cl-culprit mp-home 0< 0= and 0= if exit then
  s" ; it is of the module " msg+ cl-culprit mp-home in-module
  s" , and Lean does not check imports" msg+ ;
: needs-text ( -- s )
  cl-culprit 0<> says-use? 0= and if import-text else cl-reason counted then ;
: kernel-text ( outcome -- s )
  >r s" LeanForth's kernel refused it over the real constants of its imports (" msg-new
  r> ks-code ?dup if nip lf-diag-name else outcome-text then msg+ s" )" msg+ ;
: env-run ( -- outcome )
  now unit-cinfos @ default-fuel now unit-mutual @ if ks-run-mutual else ks-run then ;
\ The kernel's flags of an inductive block must be Lean's (add-decl.fs's built), and so
\ must the type of one of the quotient's constants (ADR 0037 Q9).
: warning-counts? ( -- flag )
  now-cinfo cinfo-kind info-quot info-induct 1+ within if ks-warned? else false then ;
\ (One that passed Lean's relaxed check, ADR 0023, stays in the file as it did in pass 1:
\ its slot says that it is relaxed, and the kernel lets no safe declaration use it.)
: kernel-asked ( -- outcome )
  0 source-run source perform  ks-relaxed? if drop outcome-ok exit then
  dup ok? if warning-counts? if drop outcome-rejected then then ;
: verdict-now ( -- )
  kernel-asked dup ok? if now unit-outcome ! ks-keep
  else dup kernel-text swap refuse-now then ;
: check-now ( -- )
  now unit-twin @ twin-other = if twin-text outcome-unsupported refuse-now exit then
  now-needs cl-ok? 0= if needs-text cl-outcome refuse-now cl-again exit then
  reach-now  now stands? if now-name mark-over then
  ['] verdict-now during-own ;
: units-checked ( -- )
  units# 0 ?do ks-broken? ?leave i unit@ unit-wanted @ if i now! check-now then loop ;

\ ---- The check.
\ The index over the parts Lean read; its refusals are a closure's, so one is begun. It
\ lets go of the modules that pass 1 read (mp-start), so pass 1's session is
\ closed before it.
: index-made ( -- outcome )
  mp-closure
  index-filled cl-outcome ;
: env-units ( -- outcome ) units-made ks-close index-made ;
\ (Lean read the main part; one that it left out has only what was read here.)
: env-main ( number -- md )
  dup modules array-size u< if module-datas swap array-uget-borrowed else mp-main then ;
create env-source   \ in /source's order
  ' env-units , ' real , ' env-seen , ' env-home , ' env-mine? , ' env-needs ,
  ' env-twin , ' env-run , ' env-opened , ' env-main ,
: over-source ( -- )
  0 source-real source @  ['] visible-now?  0 source-mine source @  ks-over! ;
: started ( -- outcome )
  0 source-units source perform dup ok? 0= if exit then drop
  over-source session-opened ;
: stopped-why ( -- )
  cl-reason ?dup if counted else
    s" the kernel's session for the imports' real constants did not open" msg-new then
  rv rv-why ! ;
lf-bridge set-current
: imports-paired ( env kenv -- outcome )
  env-source rv rv-source !  rv rv-kenv ! rv rv-env !
  ['] file-of ['] 2drop ['] 2drop mp-start  paired ;
lf-bridge-private set-current
: checked-again ( env kenv source -- outcome )
  pass-free rv rv-source ! rv rv-kenv ! rv rv-env !  mk-empty-array rv rv-hidden !
  started dup ok? 0= if stopped-why exit then
  imports-checked units-checked ks-leave ;
lf-bridge set-current
\ (Its session, and what it reads of the imports, too: no other task runs in it, and none
\ is left that waits.)
: recheck-over ( env kenv source -- outcome ) ?none-waits ['] checked-again unswitched ;
: recheck ( env kenv -- outcome ) env-source recheck-over ;
: recheck-units ( env kenv -- )
  pass-free env-source rv rv-source ! rv rv-kenv ! rv rv-env !  units-made ;
: recheck-refused? ( cinfo -- flag )
  number-of dup 0< if drop false else unit@ refused? then ;
: recheck-hidden# ( -- n )
  0 rv rv-hidden @ ?dup
  if [: ( n cinfo -- n' ) cl-written? if 1+ then ;] array-each then ;
bridge-close
base !
