\ Unit tests of action-values.fs without Lean, and of match-dependent and the measures by
\ structure: if:[ ], try[ ]try, unsafe_ (docs/user/LF_PROGRAMS.md, "Values that choose").
include ../support/tester.fs
include ../support/checks.fs
require ../../src/text/rows.fs
lf-text order+   lf-text-private order+

\ ---- The double: `double` takes a value.
: takes-double ( c-addr u -- n ) s" double" compare if takes-unknown else 1 then ;
' takes-double is takes-of
include ./reading.fs
: as-made ( c-addr u c-addr2 u2 -- flag )   \ the text made, blanks and lines as they are
  2>r result text-command = if 2r> is= else 2drop 2r> 2drop false then ;
\ v is the value of def f, which Lean reads as c-addr2 u2.
create one-value 1000 allot   variable one-value#
: put+ ( c-addr u -- ) tuck one-value one-value# @ + swap move  one-value# +! ;
: in-def ( c-addr u before-addr before-u after-addr after-u -- c-addr' u' )
  2>r 0 one-value# ! put+ put+ 2r> put+  one-value one-value# @ ;
: means ( c-addr u c-addr2 u2 -- flag )
  2>r s" def f := " s"  end f" in-def 2r>
  2>r result text-command <> if cr type 2r> 2drop false exit then
  squeezed s" def f := " nip /string  2dup 2r> is= dup 0= if >r cr type cr r> else nip nip then ;
: meaningless ( c-addr u c-addr2 u2 -- from flag )   \ from: counted from the value's begin
  2>r s" def f := " s"  end f" in-def 2r> refused-with swap s" def f := " nip - swap ;

\ ---- if:[ p ]: the names of p are known in both values, and no more behind then-else.
T{ s" 1 double if:[ k ] k 0 then-else" s" if let k := double 1 then k else 0" means
   s" 1 if:[ 0 ] 2 3 then-else double" s" double ( if let 0 := 1 then 2 else 3 )" means
   s" 1 if:[ 2 ] 3 4 if:[ 5 ] 6 7 then-else then-else" s" if let 2 := 1 then 3 else if let 5 := 4 then 6 else 7" means -> true true true }T
T{ s" 1 if:[ `( $double ) ] double 0 then-else double" s" double ( if let `( $double ) := 1 then double else 0 )" means -> true }T
T{ s" if:[ 0 ] 1 2 then-else" s" a value is missing" meaningless nip  s" 1 if:[ 0 ] 2 then-else" s" a value is missing" meaningless nip
   s" 1 if:[ ] 2 3 then-else" s" a value is missing" meaningless nip  s" 1 if:[ 0 ] 2 3" s" " meaningless nip -> true true true true }T

\ ---- try[ s catch: e t ]try.
T{ s" try[ 1 do-run catch: double double do-run ]try" s" try 1 catch double => double" means  s" try[ 1 do-run catch: _ 2 double do-run ]try" s" try 1 catch _ => double 2" means
   s" try[ 1 do-run catch: _ 2 do-run ]try double" s" double ( try 1 catch _ => 2 )" means -> true true true }T
\ Its name is over with it, and what is not closed, empty or of another block is refused.
T{ s" try[ 1 do-run catch: double 2 do-run ]try double" s" double ( try 1 catch double => 2 )" means -> true }T
T{ s" try[ 1 do-run ]try" s" 'catch: e' and an action are missing" meaningless nip  s" try[ catch: e 1 do-run ]try" s" an action is missing" meaningless nip
   s" try[ 1 do-run catch: e ]try" s" an action is missing" meaningless nip  s" try[ 1 do-run catch: e 1 do-run end try" s" " meaningless nip
   s" do[ try 1 do-run catch: e 1 do-run ]try ]do" s" " meaningless nip  s" 1 catch: e" s" " meaningless nip -> true true true true true true }T

\ ---- unsafe_ and match-dependent.
T{ s" 1 double unsafe_ double" s" double ( unsafe double 1 )" means  s" unsafe_" s" a value is missing" meaningless nip -> true true }T
T{ s" do[ 1 match-dependent | 0 => 2 do-run end match ]do" s" do match ( dependent := true ) 1 with | 0 => 2" means
   s" do[ match-dependent | 0 => 2 do-run end match ]do" s" a value to match is missing" meaningless nip -> true true }T

\ ---- How a function ends: by its structure.
T{ s" def f := 1 termination-by-structural 2 end f" s" def f := 1 termination_by structural 2" reads
   s" def f := 1 termination-by-structural[ double ] double end f" s" def f := 1 termination_by structural double => double" reads
   s" def f := 1 termination-by-structural end f" s" a value is missing" refused-with nip -> true true true }T
.( tests/text/action-values.fs: all tests passed) cr bye
