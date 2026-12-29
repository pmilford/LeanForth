\ Layer entry of bin/leanforth check --olean as olean.fs, whose words then get machine
\ code (src/cli/machine-code.fs). The launcher chooses it (scripts/leanforth-run.sh).
require ../lib/native/noted.fs
require ./olean.fs
require ../cli/machine-code.fs
machine-code-made
