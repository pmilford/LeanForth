\ Which words lead to machine code now, asked of the words themselves (their first cell), not
\ of the generator's tables. Test-only. After src/lib/native/translate.fs.
\   leads-to-code? ( xt -- flag )
require ../../src/lib/native/translate.fs
lf-native order+
: code-address? ( x -- flag ) code-base code-here within ;
: leads-to-code? ( xt -- flag ) >body @ code-address? ;
previous
