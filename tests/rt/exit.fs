\ The process exit code of io-exit (src/rt/io.fs): make test-rt-exit runs this file and
\ expects the exit code 3 (lean_io_exit).
require ../../src/rt/io.fs
lf-rt order+
\ bye is never reached when io-exit works; when it returns, bye ends Gforth with 0, which
\ the target refuses, instead of waiting for input.
3 io-exit bye
