\ Names that Lean made up, written out as data, for the tests of --compare (compare.fs, staged.fs):
\   q ( K N -- e ) for r._@.M.N._hygCtx._hyg.K, and the parts to write others with;
\   in-sign ( e -- cinfo ) a constant like Lean's helper of a file's own sign, of the value e;
\   in-open-sign, in-scoped-sign the same of a sign that is not local; and
\   as-defn ( value type name -- cinfo ) one like it in part. Needs support.fs, env-double.fs and
\   bridge/closure.fs's dotted.
: dcst ( c-addr u -- e ) dotted 0 box expr-mk-const ;
: num-as ( n m type -- e )   \ OfNat.ofNat type n (instOfNatNat m)
  swap >r >r nat-lit s" OfNat.ofNat" dcst r> app swap app s" instOfNatNat" dcst r> nat-lit app app ;
: num-of ( n m -- e ) s" Nat" dcst num-as ;
: q0 ( -- e ) s" Lean.Name.anonymous" dcst ;
: q. ( e c-addr u -- e' ) 2>r s" Lean.Name.mkStr" dcst swap app 2r> str-lit app ;
: q-with ( e number -- e' ) >r s" Lean.Name.mkNum" dcst swap app r> app ;
: q# ( e n -- e' ) dup num-of q-with ;
: q-made ( K N M-addr M-u x-addr x-u -- e )
  q0 -rot q. s" _@" q. -rot q. swap q# s" _hygCtx" q. s" _hyg" q. swap q# ;
: q ( K N -- e ) s" M" s" r" q-made ;
: around ( e -- e' ) >r s" f" cst r> app s" p" cst app ;   \ a place in a term
: as-defn ( value type name -- cinfo )
  own {: v t n all :} n none t cval v 1 regular all 1 defn-val 1 decl ci ;
: macro-type ( -- e ) s" Lean.Macro" dcst ;
: private-name ( c-addr u -- name ) 2>r s" _private" nm s" M" nm. 0 nm# 2r> nm. ;
: sign-name ( -- name ) s" _aux_M___macroRules__private_M_0_term_x__1" private-name ;
: in-sign ( e -- cinfo ) macro-type sign-name as-defn ;
\ That of a sign for all files, and in a namespace: of a name that is not private.
: in-open-sign ( e -- cinfo ) macro-type s" _aux_M___macroRules_term_x_1" nm as-defn ;
: in-scoped-sign ( e -- cinfo )
  macro-type s" A" nm s" _aux_M___macroRules_A_term_x_1" nm. as-defn ;
\ Six like it but for one thing, of the value e: another type; a name that is the user's own,
\ private or not, only like the helper's, or with a number behind; a theorem.
: other-typed ( e -- cinfo ) type0 sign-name as-defn ;
: named-so ( e name -- cinfo ) >r macro-type r> as-defn ;
: open-named ( e -- cinfo ) s" which" nm named-so ;
: own-named ( e -- cinfo ) s" which" private-name named-so ;
: like-named ( e -- cinfo ) s" x___macroRules_term_x_1" private-name named-so ;
: numbered-so ( e -- cinfo ) sign-name 1 nm# named-so ;
: thm-named ( e -- cinfo )
  sign-name own {: v n all :} n none macro-type cval v all thm-val 2 decl ci ;
6 constant #no-signs
create no-signs ' other-typed , ' open-named , ' own-named , ' like-named , ' numbered-so , ' thm-named ,
: no-sign ( e i -- cinfo ) cells no-signs + @ execute ;
: no-signs-with ( i -- c1 c2 ) >r 1 2 q r@ no-sign  1 3 q r> no-sign ;
