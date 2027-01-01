\ Unit tests of src/lib/texts.fs, tables of short texts and their search,
\ outside the checker, in the classes of
\ docs/development/TEST_COVERAGE_REVIEW.md. Interfaces: the public words
\ and hidden helpers, the header's example, stack effects. Results: an
\ empty table, one text, several lines of texts+, the first hit in table
\ order (its entry, texts-find, and its index, texts-index: 0 for the
\ first, -1 for none), x handed to the test unchanged, a test that never
\ answers true,
\ the shortest and longest texts, a text of 0 or 256 characters refused
\ (abort) with nothing laid down, alignment after a table; a name read
\ across lines and none at the input's end. Loaded under
\ HEX: the module must not depend on BASE. T{ }T checks results and stack
\ depth.
include ../support/tester.fs
hex require ../../src/lib/texts.fs base @ decimal constant base-after-load

T{ base-after-load -> 16 }T

\ ---- The interface (ADR 0010).
T{ [defined] texts-begin [defined] texts+ [defined] text, [defined] texts-end
   [defined] text-next [defined] texts-find [defined] texts-index [defined] texts-at
   -> true true true true true true true true }T
T{ [defined] text-room [defined] texts-hit? -> false false }T

\ ---- The header's example.
texts-begin texts+ dup drop swap
texts-end constant stack-words
: starts? ( char c-addr u -- flag ) drop c@ = ;
T{ char s ' starts? stack-words texts-find count s" swap" compare -> 0 }T
T{ char r ' starts? stack-words texts-find -> 0 }T
T{ char s ' starts? stack-words texts-index char r ' starts? stack-words texts-index
   -> 2 -1 }T
\ texts-at: the text at index k, 0 the first; at or past the end the
\ end's empty text (u = 0), never a read past the table.
2variable sought   s" drop" sought 2!
T{ sought ' text-at= stack-words texts-index  sought s" dro" text-at= -> 1 false }T
\ text-entry: the entry that is that very text, not one that begins with it; 0 for none.
T{ s" drop" stack-words text-entry count s" drop" compare -> 0 }T
T{ s" dro" stack-words text-entry  s" drops" stack-words text-entry
   s" " stack-words text-entry -> 0 0 0 }T
T{ 0 stack-words texts-at s" dup" compare 2 stack-words texts-at s" swap" compare -> 0 0 }T
T{ 1 stack-words texts-at s" drop" compare 3 stack-words texts-at nip -> 0 0 }T
texts-begin texts-end constant empty-at
T{ 5 s" dup" empty-at text-entry -> 5 0 }T
\ text-index: which entry that is; -1 for none.
T{ s" dup" stack-words text-index  s" drop" stack-words text-index
   s" swap" stack-words text-index -> 0 1 2 }T
T{ s" swa" stack-words text-index  s" swaps" stack-words text-index
   5 s" dup" empty-at text-index -> -1 -1 5 -1 }T
T{ 9 stack-words texts-at nip 0 empty-at texts-at nip 1 empty-at texts-at nip -> 0 0 0 }T

\ ---- Order and x: the first hit wins; x reaches every call unchanged.
: same? ( c-addr1 c-addr u -- flag ) rot count compare 0= ;
create key-drop 4 c, char d c, char r c, char o c, char p c,
T{ key-drop ' same? stack-words texts-find text-next count s" swap" compare -> 0 }T
texts-begin texts+ ab abc ab
texts+ xyz
texts-end constant repeats
: first-a? ( char c-addr u -- flag ) drop c@ = ;
T{ char a ' first-a? repeats texts-find dup repeats = swap c@ -> true 2 }T
T{ char x ' first-a? repeats texts-find count s" xyz" compare -> 0 }T
variable calls
: never ( x c-addr u -- flag ) 2drop drop 1 calls +! false ;
T{ 0 calls ! 7 ' never repeats texts-find calls @ -> 0 4 }T
\ texts-index: the first hit's index, counted in table order over the
\ lines of texts+ (the second "ab" is never reached); x reaches every call;
\ a test that never answers true runs once per text and gives -1.
T{ char a ' first-a? repeats texts-index char x ' first-a? repeats texts-index
   -> 0 3 }T
T{ key-drop ' same? stack-words texts-index -> 1 }T
T{ 0 calls ! 7 ' never repeats texts-index calls @ -> -1 4 }T

\ ---- The empty table and the edges of a text's length.
texts-begin texts-end constant none
T{ 0 calls ! 7 ' never none texts-find calls @ none c@ -> 0 0 0 }T
T{ 0 calls ! 7 ' never none texts-index calls @ -> -1 0 }T
texts-begin s" q" text, 255 pad c! pad 1+ 255 char z fill pad 1+ 255 text, texts-end
  constant edges
T{ edges count nip edges text-next c@ -> 1 255 }T
T{ edges text-next text-next c@ -> 0 }T
T{ char z ' first-a? edges texts-index char q ' first-a? edges texts-index -> 1 0 }T
\ Refused lengths abort before laying anything down (the 255 is kept: a
\ table under way, ended below).
: refused? ( c-addr u -- flag )
  here >r ['] text, catch dup if nip nip then 0<> here r> = and ;
T{ pad 0 refused? pad 256 refused? pad 255 refused? -> true true false }T
texts-end
\ The dictionary is aligned after a table.
texts-begin texts+ odd
texts-end constant odd-table
T{ here aligned here = odd-table c@ -> true 3 }T
\ A \ comment ends a line's texts (review reuse-front-a note 8); a text
\ that only starts with \ is a text.
texts-begin texts+ one \ two three
texts+ \x four \
texts-end constant commented
T{ commented count s" one" compare commented text-next count s" \x" compare -> 0 0 }T
T{ commented text-next text-next count s" four" compare -> 0 }T
T{ commented text-next text-next text-next c@ -> 0 }T
\ parse-name-across: the next name on this line, on a later line past
\ the line's end (review omega-1 M1), the empty text at the end of an
\ EVALUATEd string.
T{ parse-name-across here nip -> 4 }T
T{ parse-name-across
   later s" later" compare -> 0 }T
T{ s" parse-name-across" evaluate nip s" parse-name-across  " evaluate nip -> 0 0 }T

T{ depth -> 0 }T
cr .( texts.fs: all tests passed) cr
bye
