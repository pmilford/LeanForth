\ bin/leanforth check --olean's entry (translation route slice 6d;
\ docs/user/COMMAND_LINE.md, "Lean's module files"): the checker's command line
\ (cli-checker.fs), the runtime with its module file reader (rt.fs), and cli/olean.fs
\ with the kernel bridge's writer of the module files' constants
\ (bridge/module-export.fs), and cli/library.fs for --session.
\ scripts/leanforth-run.sh starts it for a check
\ with --olean, with the larger stacks the writer's recursion needs.
require ./cli-checker.fs
require ./rt.fs
require ../cli/olean.fs
require ../cli/library.fs
