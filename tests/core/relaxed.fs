\ The Forth side of tests/core/relaxed.py (ADR 0023): each case file of
\ tests/core/relaxed/, checked by tests/core/inductive-table.fs's
\ table-case, whose verdict column says `relaxed` for a declaration that
\ passed Lean's relaxed check. Test-only; nothing here accepts anything.
include inductive-table.fs
require ../../src/kernel/check-mutual.fs
: relaxed-verdict ( d -- )
  dup lf-env-relaxed if drop ." relaxed" else table-verdict then ;
' relaxed-verdict is table-verdict-of
