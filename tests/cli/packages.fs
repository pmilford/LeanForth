\ Unit tests of cli/packages.fs: the list of packages read from files in a scratch folder,
\ whose folders are real ones there; whose a module is; and what is no such list.
include ../support/tester.fs
include ../support/scratch.fs
require ../../src/load/elab.fs
require ../../src/cli/packages.fs
require ../../src/lib/proc-status.fs
decimal
lf-rt order+ lf-lib order+ lf-lib-private order+ lf-bridge order+ lf-bridge-private order+
wordlist dup order+ set-current
s" packages" scratch-file 2constant top
: shell ( c-addr u -- ) s" cd '" top s+ s" ' && " s+ 2swap s+ system $? 0<> abort" shell" ;
s" mkdir -p '" top s+ s" '" s+ system
s\" mkdir -p lib/src 'my \"lib' && ln -s lib/src link" shell
json-tools-made
2variable listed   \ the file's name below TOP
s" list.json" listed 2!
: list-name ( -- c-addr u ) top s" /" s+ listed 2@ s+ ;
: put ( c-addr u -- ) list-name w/o create-file throw >r r@ write-file throw r> close-file throw ;
: whole ( c-addr u -- c-addr' u' )   \ the objects of the packages, in a list
  s\" {\"format\":\"leanforth-packages\",\"version\":\"0.1\",\"packages\":[" 2swap s+ s" ]}" s+ ;
: stops? ( xt -- flag ) catch dup if drop true then ;   \ ( xt: -- )
: read-listed ( -- ) packs-free list-name packages-read ;
: got ( c-addr u -- flag ) put ['] read-listed stops? 0= ;   \ that text read as the list
: why? ( c-addr u -- flag ) el el-why @ string-of 2swap search nip nip ;
: wrong ( c-addr u -- flag ) whole got 0= s" no list as schemas/packages-0.1.schema.json has it" why? and ;
: named ( c-addr u -- c-addr' u' ) package-of pk-name @ string-of ;
: barred ( array -- c-addr u )   \ its texts, each with a | behind it
  s" " msg-new swap [: string-text msg+ s" |" msg+ ;] array-each string-text ;
: number-of ( -- n ) 0 [: drop 1+ ;] packages-each ;

s\" {\"roots\":[\"Init\",\"Std\"],\"folder\":\"lib/src\",\"options\":[\"a.b=true\",\"c=x=y\"]},"
s\" {\"name\":\"my\",\"roots\":[\"Mine\"],\"folder\":\"my \\\"lib\"}" s+ 2constant two
T{ two whole got  s" Init.Data.Nat" named nip  s" Mine" named s" my" compare -> true 0 0 }T
T{ s" Std" package-of pk-options @ barred s" a.b=true|c=x=y|" compare  s" Std.A" package-of pk-roots @ barred s" Init|Std|" compare
   s" Std" package-of pk-real @ string-text  top s" /lib/src" s+ real-folder drop string-text compare  s" Mine" package-of pk-options @ -> 0 0 0 0 }T
\ A folder as it was given, the list's before it; an absolute one alone, a link's real path.
T{ s" Mine.A" package-of pk-folder @ string-text top s\" /my \"lib" s+ compare -> 0 }T
T{ s\" {\"roots\":[\"A\"],\"folder\":\"" top s+ s\" /link\"}" s+ whole got
   s" A" package-of pk-folder @ string-text top s" /link" s+ compare
   s" A" package-of pk-real @ string-text top s" /lib/src" s+ real-folder drop string-text compare -> true 0 0 }T
\ No package has it: a root is a whole first part.
T{ two whole got  [: s" Initial.X" package-of drop ;] stops?  s" no package of the list has the module 'Initial.X'" why? -> true true true }T
\ One list after the other, each for itself; its sum is that of its bytes.
T{ two whole got  packages-sum string-text two whole digest$ compare  number-of -> true 0 2 }T
T{ s\" {\"roots\":[\"A\"],\"folder\":\".\"}" whole got  number-of  s" A" package-of pk-real @ string-text top real-folder drop string-text compare -> true 1 0 }T
\ The list named without a folder: its folder is the one of the run.
: from-top ( -- ) packs-free s" list.json" packages-read ;
T{ pad 1000 get-dir nip 0<>  top set-dir throw  ' from-top stops?  s" A" package-of pk-folder @ string-text top real-folder drop string-text s" /." s+ compare -> true false 0 }T

\ The workspace: the list's folder, or the one named, from there.
: spaced ( c-addr u -- c-addr' u' ) s\" {\"format\":\"leanforth-packages\",\"version\":\"0.1\"," 2swap s+ s\" \"packages\":[" s+
  s\" {\"roots\":[\"A\"],\"folder\":\".\"}]}" s+ ;
: space-is? ( c-addr u -- flag ) top 2swap s+ real-folder drop string-text packages-space string-text compare 0= ;
T{ s" list.json" listed 2!  s" " spaced got  s" /" space-is?  s\" \"workspace\":\"link/..\"," spaced got  s" /lib" space-is? -> true true true true }T
T{ s\" \"workspace\":\"none\"," spaced got  s" there is no folder '" why?  s\" \"workspace\":\"\"," spaced got  s\" \"workspace\":1," spaced got
   -> false true false false }T

\ ---- Without a list: one package, for every module.
: alone ( c-addr u -- ) packs-free top 2swap s+ 0 package-alone ;
T{ s" /lib" alone  s" Any.Thing" package-of dup pk-name @ swap pk-options @  packages-sum packages-space -> 0 0 0 0 }T
T{ [: s" /none" alone ;] stops?  s" --source: there is no folder '" why? -> true true }T

\ ---- What is no list.
: one ( c-addr u -- c-addr' u' ) s\" {\"roots\":[\"A\"],\"folder\":\".\"" 2swap s+ s" }" s+ ;
T{ s" " one whole got  s\" ,\"options\":[]" one whole got -> true true }T
T{ s" " wrong  s" 1" wrong  s" [] " wrong  s" {}" wrong -> true true true true }T
T{ s" " got  s" [" got  s" []" got  s" {}" got  s" null" got -> false false false false false }T
T{ s\" ,\"option\":[]" one wrong  s\" ,\"roots\":[\"B\"]" one wrong  s\" ,\"name\":\"a\",\"name\":\"a\"" one wrong
   s\" ,\"name\":1" one wrong  s\" ,\"name\":\"\"" one wrong  s\" ,\"name\":null" one wrong -> true true true true true true }T
T{ s\" ,\"options\":\"a=b\"" one wrong  s\" ,\"options\":[1]" one wrong  s\" ,\"options\":[\"a\"]" one wrong
   s\" ,\"options\":[\"=b\"]" one wrong  s\" ,\"options\":[\"a=\"]" one whole got -> true true true true true }T
T{ s\" {\"roots\":[\"A\"]}" wrong  s\" {\"folder\":\".\"}" wrong  s\" {\"roots\":[],\"folder\":\".\"}" wrong
   s\" {\"roots\":[\"A.B\"],\"folder\":\".\"}" wrong  s\" {\"roots\":[\"\"],\"folder\":\".\"}" wrong
   s\" {\"roots\":\"A\",\"folder\":\".\"}" wrong  s\" {\"roots\":[\"A\"],\"folder\":\"\"}" wrong -> true true true true true true true }T
: headed ( format-addr format-u version-addr version-u -- c-addr u )
  2>r s\" {\"format\":\"" 2swap s+ s\" \",\"version\":\"" s+ 2r> s+ s\" \",\"packages\":[" s+ s" " one s+ s" ]}" s+ ;
T{ s" leanforth-packages" s" 0.1" headed got  s" leanforth-packages" s" 0.2" headed got  s" leanforth" s" 0.1" headed got
   s" " one whole 1- s\" ,\"more\":1}" s+ got  s" " one whole s"  {}" s+ got -> true false false false false }T
T{ s\" {\"roots\":[\"A\",\"A\"],\"folder\":\".\"}" whole got  s" a root stands there twice" why?
   s" " one s" ," s+ s" " one s+ whole got  s" a root stands there twice" why? -> false true false true }T
T{ s\" {\"roots\":[\"A\"],\"folder\":\"none\"}" whole got  s" --packages: there is no folder '" top s+ s" /none'" s+ why? -> false true }T
\ A file that is not there, or a folder; and one that is too long.
T{ s" none.json" listed 2!  ' read-listed stops?  s" cannot read '" why?
   s" lib" listed 2!  ' read-listed stops?  s" cannot read '" why? -> true true true true }T
s" list.json" listed 2!
\ The bytes of a list are let go: twenty readings of a long one take no more room than one.
: long-list ( -- c-addr u ) 300000 allocate throw dup 300000 blank 300000  two whole s+ ;
: twenty-read ( -- u )   \ by how much what the process holds has grown
  read-listed  resident-bytes 0= abort" resident"  20 0 do read-listed loop
  resident-bytes 0= abort" resident" swap - ;
T{ long-list put twenty-read 2000000 <  number-of -> true 2 }T
s" long.json" listed 2!   s" head -c 1000001 /dev/zero | tr '\0' ' ' > long.json" shell
T{ ' read-listed stops?  s" more than 1 MB" why? -> true true }T
cr .( tests/cli/packages.fs: all tests passed) cr
bye
