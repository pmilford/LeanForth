\ Layer entry of bin/leanforth elab (docs/user/ELAB.md): all of bin/leanforth run's
\ (src/load/run.fs), then the command (src/cli/elab.fs; over many files,
\ src/cli/elab-all.fs; LeanForth texts, src/cli/text.fs and statement.fs; with --final,
\ src/cli/final-run.fs; with --kept, src/cli/elab-kept.fs), bin/leanforth warm's
\ (src/cli/warm.fs), bin/leanforth build's (src/cli/build.fs) and bin/leanforth seeds'
\ (src/cli/seeds.fs, after it), whose imports of Lean functions are made here and bound
\ when the seeds are compiled.
require ./run.fs
require ../cli/elab.fs
require ../cli/elab-all.fs
require ../cli/statement.fs
require ../cli/judged.fs
require ../cli/text-out.fs
require ../cli/final-run.fs
require ../cli/elab-kept.fs
require ../cli/warm.fs
require ../cli/seeds.fs
lf-bridge order+
