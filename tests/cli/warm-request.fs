\ Unit tests of src/cli/warm-request.fs: a request to bin/leanforth warm, read from a line:
\ a file's name, or a JSON object; every reason for which one is refused; that nothing of a
\ request stays for the next one. Gforth 1.0.
include ../support/scratch.fs
include ../support/heap-watch.fs
include ../bridge/support.fs
require ../../src/load/elab.fs
lf-bridge-private order+  lf-il order+
wordlist dup order+ set-current
60 4096 requests-begin
\ (A request's text can be changed by its reading, so each is a copy.)
create line 5000 allot
: read ( c-addr u -- c-addr' u' ) dup >r line swap move line r> request-read ;
: fine? ( c-addr u -- flag ) read nip 0= ;
: refused ( c-addr u -- c-addr' u' ) read ;
: text? ( c-addr u -- flag ) rq rq-text @ dup if string-text compare 0= else drop 2drop false then ;
: id? ( c-addr u -- flag ) rq rq-id @ dup if string-text compare 0= else drop 2drop false then ;
: file? ( c-addr u -- flag ) rq rq-file @ dup if string-text compare 0= else drop 2drop false then ;
: limits? ( n1 n2 -- flag ) rq rq-megabytes @ = swap rq rq-seconds @ = and ;
: known ( c-addr u -- flag ) s" a member of the request is not known, or is there twice" compare 0= ;
: kinds ( c-addr u -- flag ) s" id, op, file, text and after are texts" compare 0= ;
: limited ( c-addr u -- flag )
  s" seconds and memoryMB are whole numbers, from 1 to the limits of the run" compare 0= ;
: one-of ( c-addr u -- flag ) s" an attempt has a text or a file" compare 0= ;

\ A line is a file's name, up to a carriage return.
create path 300 allot   variable path#
s" A.lean" scratch-file dup path# ! path swap move
: a.lean ( -- c-addr u ) path path# @ ;
: put ( c-addr u -- ) a.lean w/o create-file throw >r r@ write-file throw r> close-file throw ;
s\" theorem t : 1 = 1 := rfl\n" put
T{ a.lean fine?  a.lean file?  s\" theorem t : 1 = 1 := rfl\n" text?
   rq rq-op @  60 4096 limits?  rq rq-id @ -> true true true op-try true 0 }T
T{ s" none.lean" read s" the file cannot be read" compare  rq rq-text @ -> 0 0 }T
\ A pipe with a name or a folder is not opened: nobody may write there.
: shell ( c-addr u -- ) system $? 0<> abort" shell" ;
: pipe-made ( c-addr u -- ) s" mkfifo '" 2swap s+ s" '" s+ shell ;
: pipe$ ( -- c-addr u ) s" A.pipe" scratch-file ;
pipe$ pipe-made
T{ pipe$ read s" the file cannot be read" compare  s" ." read s" the file cannot be read" compare
   -> 0 0 }T
pipe$ delete-file throw
\ A plain file that this user may not read.
s" chmod 000 '" a.lean s+ s" '" s+ shell
T{ a.lean read s" the file cannot be read" compare -> 0 }T
\ Ctrl-C while the file is read is not a file that cannot be read.
: breaks-in ( c-addr u -- ) 2drop user-interrupt throw ;
T{ s" " read s" this can be no file's name" compare  s\" \x01" read s" this can be no file's name" compare
   -> 0 0 }T

\ A JSON object, with every member; the next request has nothing of it.
T{ s\" {\"id\":\"a\",\"text\":\"x\\ny\",\"seconds\":5,\"memoryMB\":100,\"op\":\"try\"}" fine?
   s" a" id?  s\" x\ny" text?  5 100 limits?  rq rq-file @ -> true true true true 0 }T
T{ s\" {\"text\":\"\"}" fine?  s" " text?  rq rq-id @  60 4096 limits? -> true true 0 true }T
T{ s\" {\"op\":\"status\"}" fine? rq rq-op @  s\" {\"op\":\"end\",\"id\":\"e\"}" fine? rq rq-op @
   rq rq-text @ -> true op-status true op-end 0 }T
\ The greatest and the least limits; one over and one under.
T{ s\" {\"text\":\"\",\"seconds\":60,\"memoryMB\":4096}" fine?  s\" {\"text\":\"\",\"seconds\":1,\"memoryMB\":1}" fine?
   s\" {\"text\":\"\",\"seconds\":61}" refused limited  s\" {\"text\":\"\",\"seconds\":0}" refused limited
   s\" {\"text\":\"\",\"memoryMB\":4097}" refused limited  s\" {\"text\":\"\",\"memoryMB\":0}" refused limited
   s\" {\"text\":\"\",\"seconds\":\"5\"}" refused limited  s\" {\"text\":\"\",\"seconds\":-1}" refused limited
   -> true true true true true true true true }T

\ An id: once, short, with no control character; one that was refused for something else is
\ named in the answer and used up.
: long ( n -- c-addr u )   \ a request whose id has n bytes
  {: n :}  s\" {\"text\":\"\",\"id\":\"" tuck pad swap move {: k :}
  pad k + n [char] i fill  s\" \"}" pad k + n + swap move  pad k n + 2 + ;
T{ s\" {\"text\":\"\",\"id\":\"a\"}" read s" this id was used before" compare  s" a" id? -> 0 true }T
T{ 200 long fine?  201 long read s" an id has from 1 to 200 bytes" compare  rq rq-id @
   s\" {\"text\":\"\",\"id\":\"\"}" read s" an id has from 1 to 200 bytes" compare -> true 0 0 0 }T
T{ s\" {\"text\":\"\",\"id\":\"p\\nq\"}" read s" an id has no control character" compare  rq rq-id @ -> 0 0 }T
T{ s\" {\"text\":\"\",\"id\":\"p\"}" fine?  s\" {\"text\":\"\",\"id\":\"pq\"}" fine?  s\" {\"text\":\"\",\"id\":\"q\"}" fine?
   -> true true true }T
T{ s\" {\"id\":\"k\",\"x\":1}" refused known  s" k" id?  s\" {\"text\":\"\",\"id\":\"k\"}" fine? -> true true false }T

\ What is no request.
T{ s" {" read s" the line is no JSON text" compare  s\" {\"text\":\"\"} x" read s" the line is no JSON text" compare
   -> 0 0 }T
T{ s\" {\"text\":1}" refused kinds  s\" {\"id\":1}" refused kinds  s\" {\"op\":[]}" refused kinds
   s\" {\"file\":null}" refused kinds  s\" {\"after\":2}" refused kinds -> true true true true true }T
T{ s\" {\"text\":\"\",\"text\":\"\"}" refused known  s\" {\"text\":\"\",\"y\":\"\"}" refused known
   s\" {\"y\":{\"text\":\"\"}}" refused known -> true true true }T
T{ s\" {\"op\":\"stop\"}" read s" op is try, status or end" compare -> 0 }T
\ An earlier attempt to go on from: `after` names it, `keep` is for the next ones; with
\ `after` it is meant when it is not given. The next request has neither.
: keep? ( -- flag ) rq rq-keep @ ;
: after? ( c-addr u -- flag ) rq rq-after @ dup if string-text compare 0= else drop 2drop false then ;
T{ s\" {\"text\":\"\",\"id\":\"g\",\"keep\":true}" fine? keep? rq rq-after @
   s\" {\"text\":\"\",\"id\":\"h\",\"after\":\"g\"}" fine? keep? s" g" after?
   s\" {\"text\":\"\",\"after\":\"g\",\"keep\":false}" fine? keep? s" g" after?
   s\" {\"text\":\"\"}" fine? keep? rq rq-after @
   -> true true 0  true true true  true false true  true false 0 }T
: bool-kind ( c-addr u -- flag ) s" keep and quick are true or false" compare 0= ;
T{ s\" {\"text\":\"\",\"id\":\"i\",\"keep\":1}" refused bool-kind  s\" {\"text\":\"\",\"id\":\"i2\",\"keep\":\"true\"}" refused bool-kind
   s\" {\"text\":\"\",\"id\":\"i3\",\"keep\":null}" refused bool-kind -> true true true }T
: quick? ( -- flag ) rq rq-quick @ ;
T{ s\" {\"text\":\"\",\"quick\":true}" fine? quick?  s\" {\"text\":\"\",\"quick\":false}" fine? quick?
   s\" {\"text\":\"\"}" fine? quick?  s\" {\"text\":\"\",\"quick\":\"no\"}" refused bool-kind
   -> true true true false true false true }T
: nameless ( c-addr u -- flag ) s" an attempt that is kept for others to go on from has an id" compare 0= ;
T{ s\" {\"text\":\"\",\"keep\":true}" refused nameless  s\" {\"text\":\"\",\"after\":\"g\"}" refused nameless
   s\" {\"text\":\"\",\"id\":\"j\",\"after\":\"none\"}" read s" after: no request before this one had that id" compare
   s\" {\"text\":\"\",\"id\":\"j2\",\"after\":\"j2\"}" read s" after: that is the id of this request" compare
   -> true true 0 0 }T
T{ s" {}" refused one-of  s\" {\"text\":\"\",\"file\":\"A.lean\"}" refused one-of  s\" {\"op\":\"try\"}" refused one-of
   -> true true true }T
T{ s\" {\"file\":\"none.lean\",\"id\":\"n\"}" read s" the file cannot be read" compare  s" n" id? -> 0 true }T
\ Ctrl-C while the file is read goes on: it says nothing of the file.
:noname ( c-addr u -- ) 2drop user-interrupt throw ; ' slurp-file replace-word
T{ a.lean ' read catch nip nip -> user-interrupt }T
rq-free
cr .( src/cli/warm-request.fs: all tests passed) cr bye
