\ Layer entry of bin/leanforth check for a large export: cli-checker.fs, the command
\ line of exports without the front end, whose words then get machine code
\ (src/cli/machine-code.fs), if checker-translated? says so; else no generator is loaded.
\ The launcher chooses it (scripts/leanforth-run.sh).
require ../cli/code-mode.fs
checker-translated? [if] require ../lib/native/noted.fs [then]
require ./cli-checker.fs
checker-translated? [if]
require ../cli/machine-code.fs
machine-code-made
[then]
