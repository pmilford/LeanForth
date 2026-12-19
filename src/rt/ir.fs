\ The runtime words the IR's own forms compile to that the groups 1 to 9 lack
\ (src/il/RUNTIME_WORDS.md; docs/development/RUNTIME.md): Lean 4.35.0's EmitC
\ (Lean/Compiler/LCNF/EmitC.lean) emits lean_del_object for `del` (emitDel) and
\ lean_internal_panic_unreachable for `unreachable` and a case without
\ alternatives (emitUnreach). Untrusted.
\
\ del-object ( x -- ) lean_del_object (lean.h 591): an object's memory given
\ back, its children untouched (lean_free_object); a scalar left alone.
\ internal-panic-unreachable ( -- ) lean_internal_panic_unreachable
\ (object.cpp 102): "INTERNAL PANIC: unreachable code has been reached" on
\ standard error, then the THROW of every internal panic (rt-internal-panic),
\ which no Lean code catches.
\
\ State: none. Requires object.fs and nat.fs (internal-panic). Example:
\   0 1 0 alloc-ctor del-object  7 box del-object   \ both return, nothing printed

base @ decimal
require ./object.fs
require ./nat.fs

rt-open
lf-rt set-current
: del-object ( x -- ) dup scalar? if drop exit then free-object ;
: internal-panic-unreachable ( -- ) s" unreachable code has been reached" internal-panic ;
lf-rt-private set-current
rt-close
base !
