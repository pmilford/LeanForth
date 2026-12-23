\ The modules of a world of module-double.fs as another process has them that ran nothing of
\ the file: known by name and data, in Lean's order, a `module`'s main part beside its
\ private one (recheck.fs's pair, which the file's own process has no need to tell).
\ world-kenv: a Kernel.Environment with the header that lists them (borrowed). Included by
\ handed-way.fs and ../cli/elab-halves.fs.
variable world-kenv
: world-module ( r k -- r' ) {: k :}
  modules k array-uget-borrowed dup has-data? 0= if drop 0 0 mp-known exit then
  module-name over root-at {: mod main :}
  module-datas k array-uget-borrowed last-part main swap
  dup if main main 2 pick outers! then nip  mod swap mp-known ;
: world-parts ( -- )
  world-kenv @ rv rv-kenv !  0 modules array-size 0 ?do i world-module loop drop
  0 rv rv-kenv !  mp-rest ;
