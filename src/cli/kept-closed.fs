\ What the code of a Lean file may not write, rename or remove: the files that keep
\ checked proofs between runs (ADR 0029, K10; kept-run.fs says where they are). A later
\ run believes what stands there, so a bad file could have a false theorem accepted by it.
\
\   kept-closed? ( c-addr u -- flag )  for rt/io.fs's io-closed!: the name is, by whatever
\       path, link or number of an open file,
\       - one in a folder leanforth of XDG_CACHE_HOME or ~/.cache, or below it;
\       - the file that LEANFORTH_KEPT names, or an unfinished one of it (lib/partial.fs);
\       - another name of a file that begins as one of these does (a hard link, a copy);
\       - a folder or a link through which one of them is reached, there or not yet: with
\         another in its place the next run would read other files.
\       true also when there is no memory to find out
\   kept-folder ( -- s | 0 )  the first of those folders that has a name, a String, owned
\   kept-named ( -- c-addr u )  LEANFORTH_KEPT's value, or an empty text
\
\ What this stops is the file's code as LeanForth runs it: it has no way to a file but the
\ words of rt/io.fs and region-write.fs, and cannot start a program. It stops no other
\ program of the user's, so not one that the file's code changes and somebody starts
\ later; nor two files of a list that change and use one link at the same moment.
\
\ On Gforth 0.7.3, where the system is asked nothing of a file, names are compared as
\ texts and no link is seen.
\
\ State: none; the environment and the disk are asked each time.

base @ decimal
require ../lib/folders.fs
require ../lib/partial.fs      \ partial-suffix
require ../lib/text-run.fs     \ text-ends?
require ../lib/ways.fs
require ../bridge/kept-store.fs

bridge-open
lf-bridge-private set-current
: folder-below ( name-addr name-u tail-addr tail-u -- s | 0 )
  {: name n tail t :}  name n getenv dup if msg-new tail t msg+ else 2drop 0 then ;
: cache-store ( -- s | 0 ) s" XDG_CACHE_HOME" s" /leanforth" folder-below ;
: home-store ( -- s | 0 ) s" HOME" s" /.cache/leanforth" folder-below ;
: kept-folder ( -- s | 0 ) cache-store dup 0= if drop home-store then ;
: kept-named ( -- c-addr u ) s" LEANFORTH_KEPT" getenv ;
\ xt ( i*x c-addr u -- i*x flag ) on a String, which is let go; on both folders.
: text-so? ( i*x xt s|0 -- i*x flag )
  {: xt s :}  s 0= if false exit then  s string-text xt execute  s dec ;
: folder-so? ( i*x xt -- i*x flag )
  {: xt :}  xt cache-store text-so? if true exit then  xt home-store text-so? ;

: lies-in? ( c-addr u folder-addr folder-u -- c-addr u flag )
  {: a u f n :}  a u  a u folder-of plain-name f n same-file? ;
: file-part ( c-addr u -- c-addr' u' ) [char] / after-last-char ;   \ a path's file name
\ NAME itself, or NAME.partial, NAME.1.partial ..., by their last parts.
: unfinished-of? ( c-addr u name-addr name-u -- flag )
  {: a u b v :}  a u b v string-prefix? 0= if false exit then
  u v = if true exit then  a u v /string partial-suffix text-ends? ;
: of-named? ( c-addr u -- flag )
  kept-named {: a u b v :}  v 0= if false exit then
  a u folder-of b v folder-of same-file? 0= if false exit then
  a u file-part b v file-part unfinished-of? ;
: in-store? ( c-addr u -- flag )
  ['] lies-in? folder-so? if 2drop true exit then  of-named? ;

: same-as? ( c-addr u way-addr way-u -- c-addr u flag )
  {: a u b v :}  a u  a u b v same-place? ;
: on-way? ( c-addr u store-addr store-u -- c-addr u flag )
  dup if ['] same-as? way-any? else nip then ;
: leads-there? ( c-addr u -- flag )
  ['] on-way? folder-so? if 2drop true exit then  kept-named on-way? nip nip ;

: kept-closed? ( c-addr u -- flag )
  plain-name dup 0= if nip exit then
  2dup kept-store? if 2drop true exit then
  2dup ['] in-store? way-any? if 2drop true exit then  leads-there? ;
bridge-close
base !
