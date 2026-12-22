\ A command line of a test's own: argv's vector of C strings, for the words that read the
\ arguments of this process with next-arg. line{ ( -- ) starts a line, arg+ ( c-addr u -- )
\ adds an argument, words+ ( c-addr u -- ) the words of a text separated by spaces, args!
\ ( -- ) makes the line this process's arguments; the texts live until the next line{.
\ Used by tests/support/run-args.fs and tests/cli/olean.fs.
\ Example:  line{ s" check --json" words+ args! next-arg type   \ prints check
require ../../src/lib/fields.fs
create av 64 cells allot   create cbuf 16384 allot   variable c#   variable n#
: c-keep ( c-addr u -- p ) cbuf c# @ + {: c u p :} c p u move 0 p u + c! u 1+ c# +! p ;
: arg+ ( c-addr u -- ) c-keep av n# @ cells + ! 1 n# +! ;
: line{ ( -- ) 0 c# ! 0 n# ! s" test" arg+ ;
: args! ( -- ) av argv ! n# @ argc ! ;
: words+ ( c-addr u -- ) begin dup while field-next arg+ repeat 2drop ;
