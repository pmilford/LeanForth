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

context-new throw context-use
: mini ( -- c-addr u ) s" tests/syntax/mini.syntax.ndjson" ;
: t= ( c-addr u c-addr' u' -- flag ) compare 0= ;
[defined] >string-execute [if]
: quiet ( i*x xt -- j*x ) >string-execute 2drop ;
[else]
: quiet ( i*x xt -- j*x ) execute ;
[then]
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
T{ s\" @[simp, foo] #stx \"s\"" true text -> outcome-ok 0 }T
T{ s" #eval $x" true text -> outcome-unsupported 0 }T
T{ s" import" true text -> outcome-invalid 1 }T
T{ s" " true text -> outcome-ok 0 }T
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
T{ s\" {\"syntax_data\":{\"format\":\"leanforth-syntax-data\",\"format_version\":\"2\"}}\n"
   header-only read-damaged -> outcome-unsupported 1 7 }T
T{ s\" {\"syntax_data\":{\"format\":\"leanforth-syntax-data\",\"format_version\":\"1\",\"lean_version\":\"4.34.0\"}}\n"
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
  0 d# ! s\" {\"syntax_data\":{\"format\":\"leanforth-syntax-data\",\"format_version\":\"1\",\"lean_githash\":\"eb6cafb7290e8bd5f2937522d8d804f58f02bafc\",\"lean_version\":\"4.35.0\"" db+ db+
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
: sweep-run ( k -- outcome )
  context-new throw dup >r context-use heap-refusals ! mini grammar-read dup ok? if
    drop s\" import A\n#eval f (a, b) [c] ⟨d⟩ #s\n#eval (\n#eval x.1" true ['] parse-text quiet
  then grammar-free context-main context-use r> context-free drop ;
: sweep-one ( outcome -- )
  dup outcome-full = if drop 1 fulls +! exit then outcome-invalid <> if 1 bads +! then ;
: sweep ( -- fulls bads )
  0 fulls ! 0 bads ! 1 begin dup sweep-run sweep-one 1+ heap-refusals @ until
  drop 0 heap-refusals ! fulls @ bads @ ;
T{ sweep 0= swap 0> -> true true }T

bye
