/-
The options a run's command line set, which a compiled program has none of, and
Lean.profileit, which runs its function when the option `profiler` is off (part P3a of the
translation route; src/bridge/options.fs, profile.fs; with the profiler on, LeanForth stops,
status 5, where Lean prints the time): Lean.Internal.getOptionOverrides is
lean_internal_get_option_overrides, Lean's empty Options made by Lean's code through the
export lean_options_get_empty, which the dumper adds to this file's seed (runtimeCalls of
scripts/dump_ir.lean). A module file, so that `import all` reaches the private extern (and
#eval its meta import of the command elaborator); its
`-- run:` line is checked against pinned Lean's #eval by tests/il/run-fixtures.py. Made into
options.seed and options.expected by scripts/il_fixtures.py.
-/
module
import all Lean.Shell
public meta import Lean.Elab.Command
public def overridesText (n : Nat) : String :=
  toString (Lean.Internal.getOptionOverrides ()) ++ toString n
-- run: overridesText 3
public def profiled (n : Nat) : Nat := Lean.profileit "probe" {} (fun _ => n + 1)
public def profiledOn (n : Nat) : Nat :=
  Lean.profileit "probe" (Lean.Options.empty.setBool `profiler true) (fun _ => n + 1)
-- run: profiled 4
-- run: profiledOn 4 -- status 5
