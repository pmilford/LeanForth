\ Lean's functions as machine code from here on, or on another Gforth only made (unused.fs).
\ Included by tests/il/il.fs for forms.fs. Not a test by itself.
require ../../../src/il/native/compile.fs
include ./unused.fs
lean-functions-tried
native-host? [if] lf-native order+  lean-functions? native-engine? <> throw  order- [then]
