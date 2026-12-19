\ The C++ functions of Lean 4.35.0's util/options.cpp that the module initialisers reach
\ (part P3a of docs/design/TRANSLATION_ROUTE.md; docs/development/BRIDGE.md), as runtime
\ words of lf-rt. Untrusted.
\
\ internal-get-option-overrides ( unit -- opts ) is lean_internal_get_option_overrides,
\ Lean.Internal.getOptionOverrides: the option overrides Lean was built with (Shell.lean's
\ doc: those set in `stdlib_flags.h`, the stage-0 bootstrap's options; options.cpp's
\ get_option_overrides), none in a release build, so Lean's empty Options, made by Lean's
\ own code through the export lean_options_get_empty (Lean.Options.getEmpty), as
\ options.cpp's options() makes it. Pinned Lean's value is `[]`
\ (tests/il/fixtures/Options.lean).
\
\ State: none of its own (the import's xt, bound by bridge-bind). Example, the seeds of
\ Lean loaded: 0 box internal-get-option-overrides gives Lean.Options.empty.

base @ decimal
require ./words.fs

bridge-open
import: options-get-empty _private.Lean.Data.Options.0.Lean.Options.getEmpty
lf-rt set-current
: internal-get-option-overrides ( unit -- opts ) options-get-empty ;
bridge-close
base !
