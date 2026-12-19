\ Wordlists and module boundaries (ADR 0010, accepted 2026-11-03): the
\ library's public and private wordlists and the four words a module uses
\ to keep its helpers private. A module that uses them, after its header
\ and its REQUIREs:
\
\   lf-lib-private module-open      \ helpers by default
\   : helper ( -- ) ... ;
\   lf-lib set-current
\   : public-word ( -- ) ... helper ... ;
\   lf-lib-private set-current
\   ...
\   module-close
\
\ The previous compilation wordlist waits on the data stack between
\ module-open and module-close, so nested loading balances. A file that
\ keeps BASE on the stack opens after saving it and closes before
\ restoring it. lf-lib is pushed onto the search order once, when this file
\ loads, so the library's public words are visible to everything loaded
\ afterwards; lf-lib-private is searched only between module-open and
\ module-close, and by tests that ask for it with
\ `lf-lib-private order+`. Only Forth-2012 Search-Order words, but named-in.
\
\ Words defined in a word list other than the current one: named-in ( c-addr u
\ wid xt -- ) defines a word of name c-addr u in wid by xt, a defining word
\ such as CREATE, CONSTANT or : (on hosts with Gforth's NEXTNAME, which names
\ the next word defined; it is absent elsewhere); evaluate-in ( c-addr u wid
\ -- ) evaluates a text with wid the compilation word list. Both give back the
\ compilation word list they found (the runtime's inline table and forms, the
\ translation route's tables of Lean names).
\
\ Wordlists are a code-quality tool, not a trust boundary (ADR 0010,
\ decision 9). So far only the libraries written after the ADR use them;
\ the other groups' wordlists (lf-core, lf-kernel, ...) come with their
\ migration steps.
\ State: the two wordlists and the search-order entry, made once while
\ loading.
\ Example: a helper kept private, a public word that uses it; a constant made in
\ the private list by name.
\   lf-lib-private module-open
\   : twice ( n -- 2n ) 2* ;
\   lf-lib set-current
\   : quadruple ( n -- 4n ) twice twice ;
\   module-close
\   5 quadruple .  s" twice" find-name 0= .
\   7 s" seven" lf-lib-private ' constant named-in
\   s" seven" lf-lib-private search-wordlist drop execute .   \ prints: 20 -1 7

[undefined] lf-lib [if]
wordlist constant lf-lib
wordlist constant lf-lib-private
\ Push wid onto the search order, first searched; pop the first entry.
: order+ ( wid -- ) >r get-order r> swap 1+ set-order ;
: order- ( -- ) get-order nip 1- set-order ;
\ Search a module's private wordlist and compile into it, keeping the
\ previous compilation wordlist; then give that back and stop searching it.
: module-open ( private -- previous ) dup order+ get-current swap set-current ;
: module-close ( previous -- ) set-current order- ;
[defined] nextname [if]
\ Define a word of name c-addr u in wid by the defining word xt; the current list kept.
: named-in ( c-addr u wid xt -- )
  get-current >r >r set-current nextname r> execute r> set-current ;
[then]
\ Evaluate a text with wid the compilation word list; the current list kept.
: evaluate-in ( c-addr u wid -- ) get-current >r set-current evaluate r> set-current ;
lf-lib order+
[then]
