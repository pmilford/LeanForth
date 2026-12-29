\ For gforth-native.sh, after src/load/elab-native.fs: the file $LF_NATIVE_MADE gets a line
\ when LeanForth's words and the checker's among them have machine code; else the run ends.
checker-native? 0= [if] .( code-made.fs: the checker has no machine code) cr 3 (bye) [then]
s" LF_NATIVE_MADE" getenv w/o create-file throw
s" machine code" 2 pick write-line throw  close-file throw
