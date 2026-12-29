\ Panics as Lean writes them, for the tests of --compare (compare.fs, staged.fs), after
\ quoted-names.fs; l c: the line and the column.
\   panic-in ( l c decl-addr decl-u -- e )  panicWithPosWithDecl Nat i "M" decl l c "t"
\   panic-at ( l c -- e )  that in the declaration d
\   bare-panic ( l c -- e )  panicWithPos Nat i "M" l c "t"
\   other-text ( l c -- e )  as panic-at, with the text "u"
\   own-panic ( l c -- e )  as panic-at, of another function, M.panicWithPosWithDecl
\   panic-of ( line column -- e )  as panic-at, of two terms
: with-text ( e c-addr u -- e' ) str-lit app ;
: panic-head ( c-addr u -- e ) dcst s" Nat" dcst app s" i" cst app s" M" with-text ;
: at-place ( e l c -- e' ) >r dup num-of app r> dup num-of app ;
: panic-in ( l c decl-addr decl-u -- e )
  {: l c a u :} s" panicWithPosWithDecl" panic-head a u with-text l c at-place s" t" with-text ;
: panic-at ( l c -- e ) s" d" panic-in ;
: bare-panic ( l c -- e ) {: l c :} s" panicWithPos" panic-head l c at-place s" t" with-text ;
: other-text ( l c -- e )
  {: l c :} s" panicWithPosWithDecl" panic-head s" d" with-text l c at-place s" u" with-text ;
: own-panic ( l c -- e )
  {: l c :} s" M.panicWithPosWithDecl" panic-head s" d" with-text l c at-place s" t" with-text ;
: panic-of ( line column -- e )
  {: l c :} s" panicWithPosWithDecl" panic-head s" d" with-text l app c app s" t" with-text ;
