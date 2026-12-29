\ Names that Lean made up, written out as data, for the tests of --compare (compare.fs, staged.fs):
\   q ( K N -- e ) for r._@.M.N._hygCtx._hyg.K, and the parts to write others with. Needs
\   support.fs and bridge/closure.fs's dotted.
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
