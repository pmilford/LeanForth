\ Layer entry of bin/leanforth check for a large export: cli-checker.fs, the command line of
\ exports without the front end, whose words then get machine code
\ (src/cli/machine-code.fs). The launcher chooses it (scripts/leanforth-run.sh).
require ../lib/native/noted.fs
require ./cli-checker.fs
require ../cli/machine-code.fs
machine-code-made
