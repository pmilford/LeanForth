# tr-m1 progress notes (removed before the merge)
Design in short: emit.fs compiles into a given record (emit-code, em-info, expr-callee); ir-object.fs reads
IR.Decl objects by row tables; program.fs keeps the run's program (memo Decl -> record, memo Name -> record of
one env, stubs, init values); interp.fs holds Lean's rules and texts (raise/caught-text).
