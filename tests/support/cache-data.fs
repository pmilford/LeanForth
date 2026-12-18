\ Test-only: kernel/caches.fs's skeleton facts (lf-term-facts' bits) as
\ a data word of depth 0 (core/expr-data.fs, ADR 0022), so that a test can
\ compare them with lf-term-data@ (tests/core/check-declaration.fs). The
\ checker never asks it: its readers take the facts' bits as they are.
\ cd-flags ( bits -- flags ): the parameter and free-variable bits.
\ cd-word ( bits -- data true | false ): the word, or false when the range
\ does not fit below 2^20 - 1 (a word of that range is no data).
\ Example: 6 cd-word ( -> 1 lf-data-param-bit lf-data true ).
\ State: none.

require ../../src/core/expr-data.fs
require ../../src/kernel/caches.fs

: cd-flags ( bits -- flags )
  dup lf-bits-params lf-data-param-bit * swap lf-bits-fvar lf-data-fvar-bit * or ;
: cd-word ( bits -- data true | false )
  dup lf-bits-loose dup lf-data-ranges 1- u< 0= if 2drop false exit then
  swap cd-flags lf-data true ;
