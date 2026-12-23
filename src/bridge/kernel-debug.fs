\ Lean 4.35.0's kernel functions on open terms (Lean.Kernel.isDefEq, whnf
\ and check: kernel/type_checker.cpp's lean_kernel_is_def_eq,
\ lean_kernel_whnf, lean_kernel_check), as runtime words of lf-rt that
\ refuse: LeanForth's kernel checks closed declarations from records and
\ gives back no terms (docs/development/BRIDGE.md, "Adding declarations"),
\ so each gives Except.error of Kernel.Exception.other, never an answer it
\ did not compute (a wrong yes, or a term). Lean's code can go on after such an
\ error, so each is noted for elab's report, which gives status 2 for it
\ (rt/io.fs's io-asked-noted). Untrusted.
\
\ kernel-is-def-eq ( env lctx a b -- r ), kernel-whnf ( env lctx e -- r ),
\ kernel-check ( env lctx e -- r ): every argument consumed (owned, as the
\ seeds' records say); r is Except.error "LeanForth: Lean.Kernel.isDefEq is
\ not available ..." and the like.
\
\ Example: env lctx e kernel-whnf gives an Except.error.
\
\ State: none here; the notes are rt/io.fs's.

base @ decimal
require ./kexc.fs
require ../rt/io.fs

bridge-open
lf-bridge-private set-current
: unavailable ( ask c-addr u -- r )
  rot io-asked-noted  msg-new
  s"  is not available: LeanForth's kernel checks declarations, it gives no terms" msg+
  kexc-other except-error ;
lf-rt set-current
: kernel-is-def-eq ( env lctx a b -- r )
  dec dec dec dec asked-def-eq s" LeanForth: Lean.Kernel.isDefEq" unavailable ;
: kernel-whnf ( env lctx e -- r )
  dec dec dec asked-whnf s" LeanForth: Lean.Kernel.whnf" unavailable ;
: kernel-check ( env lctx e -- r )
  dec dec dec asked-check s" LeanForth: Lean.Kernel.check" unavailable ;
bridge-close
base !
