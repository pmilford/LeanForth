\ For the test of src/lib/native/asm.fs and for make_asm_bytes.py: one instruction over all
\ registers that asm.fs names (r12 as an operand is refused there).

\ Evaluate the text with ( i reg ) on the stack, for each register.
: to-each ( i c-addr u -- )
  {: x a u :} 16 0 do i 12 <> if x i a u evaluate then loop ;
