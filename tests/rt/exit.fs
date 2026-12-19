\ The process exit code of io-exit (src/rt/io.fs): make test-rt runs this file and
\ expects the exit code 3 (lean_io_exit).
require ../../src/rt/io.fs
lf-rt order+
3 io-exit
