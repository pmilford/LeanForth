\ Tests of the Lean-source parser (src/syntax/: the grammar reader, the
\ lexer, the combinators, the Pratt loop and the command loop), outside
\ the checker, on the small grammar tests/syntax/mini.syntax.ndjson: five
\ categories (term, tactic with Lean's `both` behaviour, attr with
\ `symbol`, command, stx) whose parsers use every combinator the syntax
\ data names, a scoped token and two parsers LeanForth refuses. Pinned
\ Lean's own trees are the measure's (tests/syntax/check_parse.py); these
\ tests pin each word's outcomes: trees, errors and their positions, stops
\ (unsupported, exhausted, full), damaged syntax data, the refusal of every
\ heap request in turn, and nesting as deep as the host's stacks allow.
\ The Makefile runs it with the launcher's stacks (GFORTH_OPTIONS), so 512
\ nested parentheses parse on both engines. Run from the repository root.
include ../support/tester.fs
include ../support/scratch.fs
include ../support/heap-watch.fs
require ../../src/syntax/module.fs
require ../../src/lib/text-run.fs
require ../../src/lib/texts.fs

: mini ( -- c-addr u ) s" tests/syntax/mini.syntax.ndjson" ;
: t= ( c-addr u c-addr' u' -- flag ) compare 0= ;
[defined] >string-execute [if]
: quiet ( i*x xt -- j*x ) >string-execute 2drop ;
[else]
: quiet ( i*x xt -- j*x ) execute ;
[then]
\ A primitive is registered while loading only, its argument kinds known.
: prim-code ( spec-addr spec-u -- code )
  2>r ['] noop s" zz" 2r> ['] gr-primitive catch dup if >r 2drop 2drop drop r> then ;
T{ s" q" prim-code -> -2 }T
context-new throw context-use
T{ s" p" prim-code -> -2 }T
T{ mini grammar-read -> outcome-ok }T

\ A tree as text: a node (KIND ARG...), a token its text, missing `?`.
create sx-out 8192 chars allot  variable sx-out#
: out+ ( c-addr u -- ) tuck sx-out sx-out# @ chars + swap chars move sx-out# +! ;
: sx ( stx -- )
  dup stx-kind case
    stx-missing of drop s" ?" out+ endof
    stx-atom of stx-range ps-text out+ endof
    stx-ident of stx-range ps-text out+ endof
    drop s" (" out+ dup stx-kind gr-text out+
    dup stx-args# 0 ?do s"  " out+ dup i stx-arg recurse loop drop s" )" out+ 0
  endcase ;
: in-cat ( c-addr u cat-addr cat-u -- )
  gr-name drop >r ps-open drop ps-command drop ws r> category ;
: tree$ ( -- c-addr u ) 0 sx-out# ! back sx sx-out sx-out# @ ;
: term ( c-addr u -- c-addr' u' ) s" term" in-cat tree$ ;
: term? ( c-addr u -- err? pos ) s" term" in-cat err? pos@ ;

\ Precedence, the trailing loop, longest tokens and longest match.
T{ s" a + b * c" term s" (Mini.add a + (Mini.mul b * c))" t= -> true }T
T{ s" a * b + c" term s" (Mini.add (Mini.mul a * b) + c)" t= -> true }T
T{ s" f x y" term s" (Mini.app f (null x y))" t= -> true }T
T{ s" a << b < c" term s" (Mini.lt (Mini.shl a << b) < c)" t= -> true }T
T{ s" (a)" term s" (Mini.paren ( a ))" t= -> true }T
T{ s" (a, b, c)" term s" (Mini.tuple ( a , (null b , c) ))" t= -> true }T
T{ s" (·)" term s" (Mini.hygienic ( (hygieneInfo ) · ))" t= -> true }T
T{ s" fun x => x" term s" (Mini.fun fun (null x) => x)" t= -> true }T
T{ s" λ x y ↦ x" term s" (Mini.fun λ (null x y) ↦ x)" t= -> true }T
T{ s" ⟨⟩" term s" (Mini.anon ⟨ (null) ⟩)" t= -> true }T
T{ s" ⟨a, b,⟩" term s" (Mini.anon ⟨ (null a , b ,) ⟩)" t= -> true }T
T{ s" [1, 2]" term s" (Mini.list [ (null (num 1) , (num 2)) ])" t= -> true }T
T{ s" x.1" term s" (Lean.Parser.Term.proj x . (fieldIdx 1))" t= -> true }T
T{ s" x.1?" term s" (Mini.quest (Lean.Parser.Term.proj x . (fieldIdx 1)) ?)" t= -> true }T
\ A trailing parser needs its left side's precedence: app none after #g.
T{ s" #g a b" term? -> false 5 }T
T{ s" #g a b" term s" (Mini.low #g a)" t= -> true }T
\ Of two candidates ending at one place the one without an error wins;
\ a term parsed at one place at two precedences is kept apart.
T{ s" #t a" term s" (Mini.tOk #t a)" t= -> true }T
T{ s" #k a + b" term s" (Mini.kLow #k (Mini.add a + b))" t= -> true }T
T{ s" #j a + b" term s" (Mini.jLow #j (Mini.add a + b))" t= -> true }T
T{ s" #k a + b;" term s" (Mini.kLow #k (Mini.add a + b))" t= -> true }T
T{ s" x.y?" term s" x.y?" t= -> true }T
T{ s" «x»!" term s" (Mini.bang «x» !)" t= -> true }T
T{ s" .a" term s" (Lean.Parser.Term.dotIdent . a)" t= -> true }T
T{ s" (a)!" term? -> false 3 }T
T{ s" for f x do y" term s" (Mini.for for (Mini.app f (null x)) do y)" t= -> true }T
T{ s" for (f do x) do y" term
   s" (Mini.for for (Mini.paren ( (Mini.app f (null (Mini.do do x))) )) do y)" t= -> true }T
T{ s" match a with b" term s" (Mini.match match a with b)" t= -> true }T
T{ s" by exact a; done" term s" (Mini.by by (null (Mini.exact exact a) ; (Mini.done done)))" t= -> true }T

\ Literals and identifiers, as Lean's tokenFn reads them.
T{ s" 0b101" term s" (num 0b101)" t= -> true }T
T{ s" 0o17 0xfF 1_000" term s" (Mini.app (num 0o17) (null (num 0xfF) (num 1_000)))" t= -> true }T
T{ s" 12.5" term s" (scientific 12.5)" t= -> true }T
T{ s" 1.5e-3" term s" (scientific 1.5e-3)" t= -> true }T
T{ s" 2E+10" term s" (scientific 2E+10)" t= -> true }T
T{ s" 3." term s" (scientific 3.)" t= -> true }T
T{ s" 1.f" term? -> true 0 }T
T{ s" 1e" term? -> true 1 }T
T{ s" 0x" term? -> true 2 }T
T{ s\" \"a\\n\\t\\x41\\u03b1\"" term s\" (str \"a\\n\\t\\x41\\u03b1\")" t= -> true }T
T{ s\" \"a\\\n   b\"" term s\" (str \"a\\\n   b\")" t= -> true }T
T{ s\" \"a\\\n\n b\"" term? -> true 4 }T
T{ s\" \"a\\\nb\"" term? -> false 6 }T
T{ s\" \"a\\ b\"" term? -> true 3 }T
T{ s\" \"\\q\"" term? -> true 2 }T
T{ s\" \"\\x4\"" term? -> true 4 }T
T{ s\" \"\\x" term? -> true 3 }T
T{ s\" \"\\" term? -> true 2 }T
T{ s\" \"abc" term? -> true 0 }T
T{ s" 'a'" term s" (char 'a')" t= -> true }T
T{ s\" '\\n'" term s\" (char '\\n')" t= -> true }T
T{ s" 'ab'" term? -> true 3 }T
T{ s" '" term? -> true 1 }T
T{ s\" r\"x\\y\"" term s\" (str r\"x\\y\")" t= -> true }T
T{ s\" r#\"a\"b\"#" term s\" (str r#\"a\"b\"#)" t= -> true }T
T{ s\" r#\"a" term? -> true 0 }T
T{ s" `a.b" term s" (name `a.b)" t= -> true }T
T{ s" `«x y»" term s" (name `«x y»)" t= -> true }T
T{ s" «a b».c" term s" «a b».c" t= -> true }T
T{ s" α₁" term s" α₁" t= -> true }T
T{ s" «ab" term? -> true 2 }T
T{ s" a." term? -> true 2 }T

\ Whitespace and comments.
T{ s\" a -- c\n+ b" term s" (Mini.add a + b)" t= -> true }T
T{ s" a /- x /- y -/ -/ + b" term s" (Mini.add a + b)" t= -> true }T
T{ s" a /- x" term? -> true 6 }T
T{ s\" a\tb" term? -> true 1 }T
T{ s\" a\rb" term? -> true 1 }T

\ The combinators one by one.
T{ s" #e x" term s" (Mini.expected #e x)" t= -> true }T
T{ s" #e 1" term? -> true 3 }T
T{ s" #s" term s" (Mini.skip #s (null))" t= -> true }T
T{ s" #u a" term s" (Mini.unbox #u a)" t= -> true }T
T{ s" #u a b" term s" (Mini.unbox #u (null a b))" t= -> true }T
T{ s" #l a" term s" (Mini.look #l a)" t= -> true }T
T{ s" #l 1" term? -> true 3 }T
T{ s" #n a" term s" (Mini.nf #n a)" t= -> true }T
T{ s" #n #n a" term? -> true 3 }T
T{ s" #a x : y" term s" (Mini.atomic #a x : y)" t= -> true }T
T{ s" #a y" term s" (Mini.atomic #a (null) y)" t= -> true }T
T{ s" #o ! a" term s" (Mini.opt #o (null !) a)" t= -> true }T
T{ s" #o a" term s" (Mini.opt #o (null) a)" t= -> true }T
T{ s\" #b a b\n c" term s" (Mini.app (Mini.block #b (null a b)) (null c))" t= -> true }T
T{ s\" #q a\n   b\n c" term s" (Mini.app (Mini.column #q a (null b)) (null c))" t= -> true }T
T{ s\" #p\n a" term s" (Mini.after #p a)" t= -> true }T
T{ s" #p a" term s" (Mini.after #p a)" t= -> true }T
T{ s" #h ff" term s" (Mini.hex #h (hexnum ff))" t= -> true }T
T{ s" #w xy" term s" (Mini.raw #w x y)" t= -> true }T
T{ s" #w xz" term? -> true 4 }T
T{ s" #!" term? -> true 1 }T
T{ s" #x a" term s" (Mini.space #x a)" t= -> true }T
T{ s" #x(a)" term? -> true 2 }T
T{ s" #xa" term? -> true 2 }T
\ The lexer's other paths: a decimal number with a leading 0, a number
\ followed by `..`, a binary digit out of range, a string gap at the end,
\ a character's bad escape, an identifier longer than a token it starts
\ with, a name literal's bad escape, an unterminated doc comment.
T{ s" 07" term s" (num 07)" t= -> true }T
T{ s" 1..2" term? drop -> true }T
T{ s" 0b2" term? drop -> true }T
T{ s\" \"a\\\n" term? drop -> true }T
T{ s" '\q'" term? drop -> true }T
T{ s" funny" term s" funny" t= -> true }T
T{ s" `«a" term? drop -> true }T
T{ s" #c a b" term s" (Mini.ge #c a (null b))" t= -> true }T
T{ s\" #c a\n b" term s" (Mini.app (Mini.ge #c a (null)) (null b))" t= -> true }T
\ A category the data lacks (an error, as Lean's categoryParser), a
\ parser it lacks (unsupported).
T{ s" #z a" term? -> true 3 }T
T{ s" #m a" term? drop parse-stop -> true outcome-unsupported }T
\ The combinators' other paths, on the parsers mini_syntax.py adds for
\ them: a many step of two items (wrapped) or of none (an error); node;
\ a leading precedence below an argument's; a nonreserved symbol after
\ the first token, unmatched or at the end; a forbidden word read as an
\ identifier, and a token forbidden twice; checks after an empty optional
\ and at a term's start; no saved position; an unknown stack test;
\ hygiene after no token; a candidate with two nodes, alone or beside one
\ that has one; two that tie (a choice); a parser of a closed scope.
T{ s" #v a; b;" term s" (Mini.pairs #v (null (null a ;) (null b ;)))" t= -> true }T
T{ s" #y" term? -> true 2 }T
T{ s" #d a" term s" (Mini.nodeP #d (Mini.inner a))" t= -> true }T
T{ s" f #i" term? -> false 2 }T
T{ s" #nr to" term s" (Mini.nrLater #nr to)" t= -> true }T
T{ s" #nr x" term? -> true 4 }T
T{ s" #nr 5" term? -> true 4 }T
T{ s" #nr" term? -> true 3 }T
T{ s" #nt do" term s" (Mini.nrTok #nt do)" t= -> true }T
T{ s" by to" term? -> true 3 }T
T{ s" a" term? 2drop back missing non-none = -> true }T
T{ s" a" term? 2drop 0 tok-pos pos@ = -> true }T
\ An atom no table knows (the lexer makes none) has no candidates.
T{ s" q" term? 2drop ps-cands slab-count 0 0 0 1 2 stx-atom stx-token drop indexed
   ps-cands slab-count = -> true }T
T{ s" #fb then" term? -> true 4 }T
T{ s" for for x do y do z" term? -> true 10 }T
T{ s" #sp a" term s" (Mini.optSpace #sp (null) a)" t= -> true }T
T{ s" #ws" term? -> true 0 }T
T{ s" #!!" term s" (Mini.savedNone #!!)" t= -> true }T
T{ s" a ~" term? drop parse-stop -> false outcome-unsupported }T
T{ s" #hy" term s" (Mini.hyNone #hy (null) (hygieneInfo ))" t= -> true }T
T{ s\" #pn\nx" term s" (Mini.afterNone #pn (null) x)" t= -> true }T
T{ s" #5 a" term? -> true 4 }T
T{ s" #2 a" term s" (Mini.two2 #2 a)" t= -> true }T
T{ s" #3 a" term s" (choice (Mini.c2 #3 a) (Mini.c1 #3 a))" t= -> true }T
T{ s" #sc" term? -> true 0 }T
\ Errors inside a list, a many1Unbox, a fun's arrow, a dot, a raw
\ character and a line break: each at its place.
T{ s" [a, (b]" term? -> true 6 }T
T{ s" [a, ]" term? -> true 4 }T
T{ s" #u" term? -> true 2 }T
T{ s" fun x" term? -> true 5 }T
T{ s" . a" term? -> true 2 }T
T{ s" #w" term? -> true 2 }T
T{ s" #q a b" term s" (Mini.app (Mini.column #q a (null)) (null b))" t= -> true }T
T{ s" by a.b" term? -> true 3 }T
T{ s" #r a + b" term s" (Mini.reset #r (Mini.add a + b))" t= -> true }T

\ Errors, and the forms LeanForth does not support (the parse stops).
T{ s" a +" term? -> true 3 }T
T{ s" (a" term? -> true 2 }T
T{ s" @" term? -> true 0 }T
T{ s" ★" term? -> true 0 }T
T{ s" %% a" term? parse-stop -> true 0 outcome-unsupported }T
T{ s" %!" term? parse-stop -> true 0 outcome-unsupported }T
T{ s" $x" term? parse-stop -> true 0 outcome-unsupported }T
T{ s" a" term? parse-stop -> false 1 outcome-ok }T

\ Nesting: as deep as the host's stacks allow (parse-depth-most), then
\ exhausted; 512 levels on the launcher's stacks.
create nbuf 8192 chars allot
: nest ( n -- c-addr u )
  dup 0 ?do [char] ( nbuf i + c! loop [char] a over nbuf + c!
  dup 0 ?do [char] ) over nbuf + 1+ i + c! loop nbuf swap 2* 1+ ;
: nested? ( n -- err? stop ) nest term? drop parse-stop ;
T{ parse-depth-most 2 - nested? -> false outcome-ok }T
T{ parse-depth-most nested? -> true outcome-exhausted }T
parse-depth-most 520 > [if]
T{ 512 nested? -> false outcome-ok }T
[then]

\ The commands of a text: the header, theorems (or every command), the
\ error of a command and the recovery after it, scopes and stops.
: text ( c-addr u all? -- outcome errors ) ['] parse-text quiet parse-errors ;
T{ s\" import A\nimport B\n#eval a" true text -> outcome-ok 0 }T
T{ s" theorem t : a := b #eval c" false text -> outcome-ok 0 }T
T{ s\" #eval (a\n#eval b\n#eval (\n#eval c" true text -> outcome-invalid 2 }T
T{ s" #eval" true text -> outcome-invalid 1 }T
T{ s" ) ) #eval a" true text -> outcome-invalid 1 }T
T{ s\" open Mini.Sc\n#eval ★" true text -> outcome-ok 0 }T
T{ s\" \"#eval a\"\n#eval b" true text -> outcome-invalid 1 }T
T{ s\" open Foo\nopen Mini.Sc\nopen Mini.Sd\n#eval ☆" true text -> outcome-ok 0 }T
T{ s\" open scoped Mini.Sc\n#eval ★" true text -> outcome-ok 0 }T
T{ s\" namespace Mini.Sc\n#eval ★\nend Mini.Sc\n#eval ★" true text -> outcome-invalid 1 }T
T{ s\" section S\nopen Mini.Sc\nend S\n#eval ★" true text -> outcome-invalid 1 }T
T{ s\" section\nend\nend\n#eval a" true text -> outcome-ok 0 }T
T{ s" #eval a in #eval b" true text -> outcome-ok 0 }T
T{ s\" /-- doc -/\n#eval a" true text -> outcome-ok 0 }T
T{ s" /-- doc" true text -> outcome-invalid 1 }T
T{ s\" @[simp, foo] #stx \"s\"" true text -> outcome-ok 0 }T
T{ s" #eval $x" true text -> outcome-unsupported 0 }T
T{ s" import" true text -> outcome-invalid 1 }T
T{ s" " true text -> outcome-ok 0 }T
\ Lean's own name in « » is the key of a symbol category: @[«simp»] is
\ the simp attribute's text, which the nonreserved symbol refuses.
T{ s\" @[«simp»] #stx \"s\"" true text -> outcome-invalid 1 }T
\ Stops: an import the data does not cover (below one of its modules is
\ covered), a command that declares syntax (also after `in`), an `open`
\ whose namespace the data cannot resolve (inside a namespace, or after
\ another `open` when a scoped namespace ends with it).
T{ s\" import A.B\n#eval a" true text -> outcome-ok 0 }T
T{ s\" import Mini.var\n#eval a" true text -> outcome-ok 0 }T
T{ s\" import C\n#eval a" true text -> outcome-unsupported 0 }T
T{ s\" #eval a\n#notation x\n#eval b" true text -> outcome-unsupported 0 }T
T{ s" #eval a in #notation x" true text -> outcome-unsupported 0 }T
T{ s\" open Mini.Sc hiding a\n#eval ★" true text -> outcome-ok 0 }T
T{ s\" namespace N\nopen Mini.Sc\n#eval ★" true text -> outcome-unsupported 0 }T
T{ s\" open Mini\nopen Sc\n#eval ★" true text -> outcome-unsupported 0 }T
T{ s\" open Mini\nopen Foo\n#eval a" true text -> outcome-ok 0 }T
T{ s\" open Mini\nopen Mini.Sc\n#eval ★" true text -> outcome-ok 0 }T
T{ s\" namespace N\nopen Foo\n#eval a" true text -> outcome-ok 0 }T
\ A scoped name that ends with X but not with .X is not X's: Mini.Sc and c.
T{ s\" open Foo\nopen c\n#eval a" true text -> outcome-ok 0 }T
T{ s\" open «Mini.Sc»\n#eval a" true text -> outcome-unsupported 0 }T
\ `open X in` (Lean's withOpen, withOpenDecl; converter batch 1h): the
\ rest of the command, the term or the tactic parsed with X's scoped
\ syntax active, and after it not; a simple or scoped open only (hiding
\ activates nothing); nested; an X the data cannot resolve stops, as an
\ `open X` command's does.
T{ s\" open Mini.Sc in #eval a" true text -> outcome-ok 0 }T
T{ s\" open Mini.Sc in #eval ★" true text -> outcome-ok 0 }T
T{ s\" open Mini.Sc in #eval ★\n#eval ★" true text -> outcome-invalid 1 }T
T{ s\" open scoped Mini.Sc in #eval ★" true text -> outcome-ok 0 }T
T{ s\" open Mini.Sc hiding a in #eval ★" true text -> outcome-invalid 1 }T
T{ s\" open Foo Sc in #eval a" true text -> outcome-unsupported 0 }T
T{ s\" open «Foo» in #eval a" true text -> outcome-unsupported 0 }T
T{ s\" #eval open Mini.Sc in ★" true text -> outcome-ok 0 }T
T{ s\" #eval (open Mini.Sc in ★)\n#eval ★" true text -> outcome-invalid 1 }T
T{ s\" #eval by open Mini.Sc in exact ★" true text -> outcome-ok 0 }T
T{ s\" #eval by open Mini.Sc in exact a\n#eval ★" true text -> outcome-invalid 1 }T
T{ s\" #eval a\nopen Mini.Sc in open Mini.Sd in #eval ★ ☆" true text -> outcome-ok 0 }T
T{ s\" open Mini.Sc in open Mini.Sd in #eval a\n#eval ☆" true text -> outcome-invalid 1 }T
T{ s\" open Foo in #eval a" true text -> outcome-ok 0 }T
T{ s\" open Mini.Sc hiding a in #eval a" true text -> outcome-ok 0 }T
T{ s\" #eval open Foo in a" true text -> outcome-ok 0 }T
T{ s\" #eval by open Foo in exact a" true text -> outcome-ok 0 }T
\ A simple or scoped open's body is read with a cache of its own
\ (withNamespaces' adaptUncacheableContextFn, review of batches 1g-1h,
\ finding 4: no grammar of Init reads one place both inside and outside
\ an open, so the cache generations the text took show it); an only,
\ hiding or renaming open's body with the cache it has.
: gens ( c-addr u -- n ) true text 2drop ps ps-gens @ ;
T{ s" #eval a" gens s" open Mini.Sc in #eval a" gens s" open scoped Mini.Sc in #eval a" gens
   -> 0 1 1 }T
T{ s" #eval open Mini.Sc in by open Mini.Sd in exact a" gens -> 2 }T
T{ s" open Mini.Sc hiding a in #eval a" gens s" open Mini.Sc (a) in #eval a" gens -> 0 0 }T
\ The opens of an `open X in` are gone after it (a later open of Sc as
\ written: no open before).
T{ s\" open Foo in #eval a\nopen Sc\n#eval a" true text -> outcome-ok 0 }T
\ The namespaces an open names, with the caller's word for what is a
\ namespace (parse-each-in; Lean's resolveNamespace): the scope's
\ innermost P.X, else X; and O.X for each plain open O kept that does not
\ hide X. Each command shows the opens kept as kind (p plain, o only)
\ and texts, `;` after each (the opens of a name, `open X (a)` and
\ `renaming`, which this grammar lacks: tests/convert/convert.fs).
texts-begin texts+ Mini Mini.Sc Mini.Sd Sd Foo Foo.Bar N N.Foo Big
texts-end constant known
: hit? ( pair c-addr u -- flag ) rot 2@ compare 0= ;
2variable sought
: known? ( c-addr u -- flag ) sought 2! sought ['] hit? known texts-find 0<> ;
create opened 512 chars allot   variable opened#
: opened+ ( c-addr u -- ) tuck opened opened# @ + swap move opened# +! ;
: opened-text ( a-addr -- ) \ one open kept: its kind and texts
  dup 2@ swap md-plain = if s" p" else s" o" then opened+
  >r 2 cells + r> 0 ?do s"  " opened+ dup 2@ opened+ 2 cells + loop drop s" ;" opened+ ;
: opens-shown ( stx -- ) drop 0 opened# ! ['] opened-text parse-opens-each ;
: opens ( c-addr u -- c-addr' u' outcome ) \ the opens kept at the text's last command
  0 opened# ! ['] opens-shown ['] known? ['] parse-each-in quiet opened opened# @ rot ;
: opens? ( c-addr u c-addr' u' -- flag outcome ) 2>r opens 2r> rot >r compare 0= r> ;
T{ s\" namespace N\nopen Foo\n#eval a" s" p N.Foo;" opens? -> true outcome-ok }T
T{ s\" open Foo\nopen Bar\n#eval a" s" p Foo;p Foo.Bar;" opens? -> true outcome-ok }T
T{ s\" open Foo Bar\n#eval a" s" p Foo;p Foo.Bar;" opens? -> true outcome-ok }T
T{ s\" open Mini\nopen Sd\n#eval a" s" p Mini;p Sd;p Mini.Sd;" opens? -> true outcome-ok }T
T{ s\" namespace N\nopen _root_.Foo\n#eval a" s" p Foo;" opens? -> true outcome-ok }T
T{ s\" namespace Q.R\nopen R\n#eval a" s" p Q.R;" opens? -> true outcome-ok }T
T{ s\" namespace Mini.Sd\nopen Foo\n#eval a" s" p Foo;" opens? -> true outcome-ok }T
T{ s\" namespace Mini.Sd\nopen Min\n#eval a" s" " opens? -> true outcome-ok }T
\ An open that names no namespace, or two where Lean takes one, fails
\ whole: `open Foo Nope` keeps no open, not even Foo.
T{ s\" open Nope\n#eval a" s" " opens? -> true outcome-ok }T
T{ s\" open Foo Nope\n#eval a" s" " opens? -> true outcome-ok }T
T{ s\" open Foo hiding x\n#eval a" s" p Foo x;" opens? -> true outcome-ok }T
T{ s\" open Foo hiding x\nopen Bar\n#eval a" s" p Foo x;p Foo.Bar;" opens? -> true outcome-ok }T
T{ s\" open Foo hiding Bar\nopen Bar\n#eval a" s" p Foo Bar;" opens? -> true outcome-ok }T
T{ s\" open Mini\nopen Sd hiding z\n#eval a" s" p Mini;" opens? -> true outcome-ok }T
\ The scoped syntax of the namespaces found: inside N, Mini.Sc (no N.Mini.Sc);
\ Sc through `open Mini`; `open scoped` makes it active and keeps no open.
T{ s\" namespace N\nopen Mini.Sc\n#eval ★" s" p Mini.Sc;" opens? -> true outcome-ok }T
T{ s\" open Mini\nopen Sc\n#eval ★" s" p Mini;p Mini.Sc;" opens? -> true outcome-ok }T
T{ s\" open scoped Mini.Sc\n#eval ★" s" " opens? -> true outcome-ok }T
T{ s\" open scoped Nope\n#eval a" s" " opens? -> true outcome-ok }T
T{ s\" open «Foo»\n#eval a" s" " opens? -> true outcome-unsupported }T
\ The namespaces found are kept in md-names (4096 characters); past it the
\ parse stops, full.
: long-opens ( -- c-addr u ) \ 25 opens of Big.Big..., 199 characters each
  nbuf 0 25 0 ?do s" open Big" 2over + swap move 8 + 48 0 ?do s" .Big" 2over + swap move 4 + loop
  s\" \n" 2over + swap move 1+ loop s" #eval a" 2over + swap move 7 + ;
: yes ( c-addr u -- flag ) 2drop true ;
T{ long-opens ' drop ' yes ' parse-each-in quiet -> outcome-full }T
T{ long-opens drop 402 ' drop ' yes ' parse-each-in quiet -> outcome-ok }T
: long-open ( -- c-addr u ) \ one name longer than md-names
  s" open " nbuf swap move nbuf 5 + 4100 [char] B fill nbuf 4105 ;
T{ long-open ' drop ' yes ' parse-each-in quiet -> outcome-full }T
\ The header's own token: `prelude` in the header, an identifier after it.
T{ s\" prelude\nimport A\n#eval prelude" true text -> outcome-ok 0 }T
T{ s\" #eval prelude" true text -> outcome-ok 0 }T
\ CR LF is read as LF (Lean's crlfToLf), a lone CR kept.
T{ s\" #eval a\r\n#eval (\r\n" true text -> outcome-invalid 1 }T
\ An error at the end with no command to show: its message last.
T{ s\" #eval a\n★" true text -> outcome-invalid 1 }T
\ The message's place: the error token's, when the last token's trailing
\ whitespace does not end there.
T{ s" a b" term? 2drop 0 ps ps-tk ! msg-pos -> 0 }T
\ A tree of any height: 5,000 terms nested to the left, parsed and walked
\ (no recursion; the old recursive walks overflowed the return stack).
create hbuf 20010 chars allot
: high ( n -- c-addr u ) \ #eval a + a + ... + a, n terms
  s" #eval a" hbuf swap move 7 swap 1 ?do s"  + a" 2 pick hbuf + swap move 4 + loop hbuf swap ;
variable seen  variable deepest
: count-node ( stx depth -- outcome ) deepest @ max deepest ! drop 1 seen +! outcome-ok ;
: walked ( stx -- outcome n depth ) 0 seen ! 0 deepest ! ['] count-node md-walk seen @ deepest @ ;
T{ 5000 high false text -> outcome-ok 0 }T
T{ 5000 high 6 /string s" term" in-cat back walked -> outcome-ok 14998 4999 }T
T{ back stx-head stx-range drop back stx-tail stx-range drop -> 0 19996 }T
[defined] >string-execute [if]
: shown ( c-addr u all? -- c-addr' u' ) ['] parse-text >string-execute rot drop ;
T{ s\" theorem t : a := \"x\" #eval c" false shown
   s\" command 1:0\nnode Lean.Parser.Command.declaration\n  node null\n  node Lean.Parser.Command.theorem\n    atom \"theorem\" @0\n    ident \"t\" @8\n    atom \":\" @10\n    ident \"a\" @12\n    atom \":=\" @14\n    node str\n      atom \"\\\"x\\\"\" @17\n"
   t= -> true }T
T{ s\" #eval (\n#eval a" false shown s\" error 1:7 unexpected token\n" t= -> true }T
\ A token Lean does not know until its namespace is open; recovery skips
\ a whole token (here a string with a command in it), as consumeInput.
T{ s" #eval ★" false shown s\" error 1:6 token expected\n" t= -> true }T
T{ s" #eval %%" false shown s\" error 1:6 stopped: unsupported\n" t= -> true }T
\ A tree with an error prints its missing node.
T{ s" (a" s" term" in-cat back ' md-command >string-execute
   s\" command 1:0\nnode Mini.tuple\n  atom \"(\" @0\n  ident \"a\" @1\n  missing\n" t= -> true }T
T{ s" #notation x" false shown
   s\" error 1:0 stopped: unsupported: the file declares syntax\n" t= -> true }T
T{ s" import C" false shown
   s\" error 1:7 stopped: unsupported: an import the syntax data does not cover\n" t= -> true }T
T{ s\" import A\nimport C\nimport D" false shown
   s\" error 2:7 stopped: unsupported: an import the syntax data does not cover\n" t= -> true }T
\ The theorems after `open X in` print as the others (batch 1h); an X
\ the data cannot resolve stops at it.
T{ s\" #eval a\nopen Mini.Sc in\n#eval a" false shown s" " t= -> true }T
T{ s\" #eval a\nopen «Mini.Sc» in\n#eval a" false shown
   s\" error 2:5 stopped: unsupported: an open the syntax data cannot resolve\n" t= -> true }T
\ Atoms as JSON strings, as Lean's Json.compress writes them.
T{ s\" #eval \"a\nb\tc\"" true shown
   s\" command 1:0\nnode Mini.eval\n  atom \"#eval\" @0\n  node str\n    atom \"\\\"a\\nb\\u0009c\\\"\" @6\n"
   t= -> true }T
T{ s\" #eval a\r\n#eval b" true shown
   s\" command 1:0\nnode Mini.eval\n  atom \"#eval\" @0\n  ident \"a\" @6\ncommand 2:0\nnode Mini.eval\n  atom \"#eval\" @8\n  ident \"b\" @14\n"
   t= -> true }T
T{ s\" a\tb" true shown s\" error 1:1 tabs are not allowed; please configure your editor to expand them\n" t= -> true }T
[then]

\ Damaged syntax data: where it was found and why (grammar-error).
s" syntax-damaged.ndjson" scratch-file 2constant damaged
create dbuf 80000 chars allot  variable d#
: db+ ( c-addr u -- ) tuck dbuf d# @ chars + swap chars move d# +! ;
: d-write ( -- )
  damaged w/o create-file throw >r dbuf d# @ r@ write-file throw r> close-file throw ;
: mini-text ( -- c-addr u ) mini text-file-whole drop ;
: mini-header ( -- c-addr u ) mini-text 2dup 10 byte-scan nip - 1+ ;
: records ( -- c-addr u ) mini-text mini-header nip /string ;
: with-header ( c-addr u -- ) 0 d# ! mini-header db+ db+ d-write ;
: read-damaged ( -- outcome line code ) damaged grammar-read grammar-error ;
: header-only ( c-addr u -- ) 0 d# ! db+ d-write ;
T{ s\" {\"syntax_data\":{\"format\":\"other\"}}\n" header-only read-damaged -> outcome-invalid 1 6 }T
\ Format 1, before withOpen and withOpenDecl (converter batch 1h), and 3.
T{ s\" {\"syntax_data\":{\"format\":\"leanforth-syntax-data\",\"format_version\":\"1\"}}\n"
   header-only read-damaged -> outcome-unsupported 1 7 }T
T{ s\" {\"syntax_data\":{\"format\":\"leanforth-syntax-data\",\"format_version\":\"3\"}}\n"
   header-only read-damaged -> outcome-unsupported 1 7 }T
T{ s\" {\"syntax_data\":{\"format\":\"leanforth-syntax-data\",\"format_version\":\"2\",\"lean_version\":\"4.34.0\"}}\n"
   header-only read-damaged -> outcome-unsupported 1 8 }T
T{ s\" {\"leading\":{\"category\":\"nope\",\"first\":null,\"parser\":\"X\",\"prio\":1}}\n"
   with-header read-damaged nip -> outcome-invalid 14 }T
T{ s\" {\"parser\":{\"name\":\"A\",\"tree\":[\"skip\"]}}\n{\"parser\":{\"name\":\"A\",\"tree\":[\"skip\"]}}\n"
   with-header read-damaged -> outcome-invalid 3 15 }T
T{ s\" {\"parser\":{\"name\":\"A\",\"tree\":[\"noSuch\"]}}\n" with-header read-damaged -> outcome-invalid 2 12 }T
T{ s\" {\"parser\":{\"name\":\"A\",\"tree\":5}}\n" with-header read-damaged -> outcome-invalid 2 10 }T
T{ s\" {\"parser\":{\"name\":\"A\",\"tree\":[\"andthen\",[\"skip\"]]}}\n" with-header read-damaged nip
   -> outcome-invalid 10 }T
T{ s\" {\"other\":{}}\n" with-header read-damaged -> outcome-invalid 2 11 }T
T{ records 2dup 10 byte-scan 1 /string 2nip with-header read-damaged nip -> outcome-invalid 20 }T
T{ 0 d# ! mini-header db+ s\" {\"token\":{\"text\":\"((\"}}\n" db+ records 2dup 10 byte-scan 1 /string 2nip db+ d-write
   read-damaged nip -> outcome-invalid 21 }T
T{ s" tests/syntax/no-such.ndjson" grammar-read -> outcome-invalid }T
\ Each malformed record (code 10 at line 2, or the count, 20, after a
\ record read), each damaged header, a long line (3) and an empty file.
: bad ( c-addr u -- code ) with-header read-damaged nip nip ;
create ebuf 1024 chars allot
: kept ( -- c-addr u ) dbuf ebuf d# @ chars move ebuf d# @ ;
: cat-line ( -- c-addr u ) s\" {\"category\":{\"behavior\":\"default\",\"name\":\"term\"}}\n" ;
: after-cat ( c-addr u -- code ) 0 d# ! mini-header db+ cat-line db+ db+ d-write read-damaged nip nip ;
: reg ( c-addr u -- code ) 0 d# ! s\" {\"leading\":{\"category\":\"term\",\"parser\":\"A\"" db+ db+ s\" }}\n" db+
  kept after-cat ;
: tree ( c-addr u -- code ) 0 d# ! s\" {\"parser\":{\"name\":\"A\",\"tree\":" db+ db+ s\" }}\n" db+
  kept bad ;
: hdr ( c-addr u -- code )
  0 d# ! s\" {\"syntax_data\":{\"format\":\"leanforth-syntax-data\",\"format_version\":\"2\",\"lean_githash\":\"eb6cafb7290e8bd5f2937522d8d804f58f02bafc\",\"lean_version\":\"4.35.0\"" db+ db+
  s\" }}\n" db+ d-write read-damaged nip nip ;
: hex0 ( -- c-addr u ) s\" ,\"records_sha256\":\"0000000000000000000000000000000000000000000000000000000000000000\"" ;
T{ s\" [\"symbolNoAntiquot\",5]" tree s\" [\"symbolNoAntiquot\",\"\"]" tree -> 10 20 }T
T{ s\" [\"checkPrec\",\"x\"]" tree s\" [\"sepByNoAntiquot\",[\"skip\"],[\"skip\"],5]" tree -> 10 10 }T
T{ s\" [\"withForbiddens\",[5],[\"skip\"]]" tree s\" [\"withForbiddens\",\"x\",[\"skip\"]]" tree -> 10 10 }T
T{ s\" [5]" tree s\" {\"parser\":{\"tree\":[\"skip\"]}}\n" bad s\" {\"parser\":{\"name\":\"A\"}}\n" bad -> 10 10 10 }T
T{ s\" {\"parser\":{\"name\":\"\",\"tree\":[\"skip\"]}}\n" bad s\" {\"token\":{}}\n" bad -> 10 10 }T
T{ s\" {\"category\":{\"name\":\"c\"}}\n" bad s\" {\"category\":{\"name\":\"c\",\"behavior\":5}}\n" bad -> 10 10 }T
T{ s\" {\"category\":{\"name\":\"c\",\"behavior\":\"odd\"}}\n" bad s\" {\"category\":{\"behavior\":\"both\"}}\n" bad
   -> 10 10 }T
T{ s\" {\"leading\":{\"parser\":\"A\"}}\n" bad s\" [1]\n" bad s\" {\"a\":1,\"b\":2}\n" bad -> 10 10 10 }T
T{ s\" ,\"first\":null" reg s\" ,\"prio\":1,\"first\":[\"x\",\"x\"]" reg s\" ,\"prio\":1,\"first\":[5]" reg -> 10 20 10 }T
T{ s\" ,\"prio\":1,\"first\":\"x\"" reg s\" ,\"prio\":1" reg -> 10 10 }T
T{ 0 0 hdr s\" ,\"records_sha256\":\"xyz\"" hdr hex0 hdr -> 10 10 10 }T
T{ 0 d# ! hex0 db+ s\" ,\"records\":{}" db+ kept hdr -> 10 }T
T{ 0 d# ! hex0 db+ s\" ,\"records\":{\"category\":\"x\"}" db+ kept hdr -> 10 }T
T{ s\" x\n" header-only read-damaged nip nip s\" [1]\n" header-only read-damaged nip nip -> 4 5 }T
T{ s\" {\"a\":1,\"b\":2}\n" header-only read-damaged nip nip 0 0 header-only read-damaged -> 5 outcome-invalid 1 2 }T
T{ 0 d# ! mini-header db+ dbuf d# @ chars + 70000 char x fill 70000 d# +! s\" \n" db+ d-write
   read-damaged -> outcome-full 2 3 }T
T{ mini grammar-read -> outcome-ok }T
T{ -1 gr-text nip -> 0 }T

\ Every heap request refused in turn: each run reads the grammar and parses
\ a text in a new context, and ends ok or full, never another answer.
variable fulls  variable bads
: sweep-text ( -- c-addr u ) \ a node of 70 arguments outgrows a walk's first room
  s\" import A\nopen Mini.Sc\nnamespace Mini.Sc\n#eval f (a, b) [c] ⟨d⟩ #s (·) ★ for a do b\n#eval (\n#eval x.1\n#eval f a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a a" ;
: sweep-run ( k -- outcome )
  context-new throw dup >r context-use heap-refusals ! mini grammar-read dup ok? if
    drop sweep-text true ['] parse-text quiet
  then grammar-free context-main context-use r> context-free drop ;
: sweep-one ( outcome -- )
  dup outcome-full = if drop 1 fulls +! exit then outcome-invalid <> if 1 bads +! then ;
: sweep ( -- fulls bads )
  0 fulls ! 0 bads ! 1 begin dup sweep-run sweep-one 1+ heap-refusals @ until
  drop 0 heap-refusals ! fulls @ bads @ ;
T{ sweep 0= swap 0> -> true true }T

bye
