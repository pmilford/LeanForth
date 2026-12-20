# What a Lean environment needs on the translation route (part P3 input)

Measured 2026-12-19 for part P3a of [TRANSLATION_ROUTE.md](../design/TRANSLATION_ROUTE.md),
on the seeds of [SEED.md](SEED.md) (4.35.0, init declarations in Lean's order) with every
initialiser of Init, Std and Lean run (`failed 0`, [RUN.md](../user/RUN.md)). It is the
input list for part P3: what `Lean.mkEmptyEnvironment`, `Lean.importModules` and
`Lean.Elab.runFrontend` call that the runtime and the bridge lack, and what data an
`Environment` built without `.olean` files needs. Nothing here is a design; it records
what was run and what it reached.

## What was run

The three functions, each called from a pure function through `unsafeIO` (the run
command calls no IO function yet), in a probe file dumped with `--own` and run on top of
the three library seeds (the probe's source is in the appendix):

```sh
lean --run scripts/dump_ir.lean env.seed --file EnvCalls.lean --own
bin/leanforth run --seed init.seed --seed std.seed --seed lean.seed --seed env.seed emptyEnv 0
bin/leanforth run ... importInit 0
bin/leanforth run ... frontend 0 prelude
```

| Call | Pinned Lean | LeanForth (gforth-fast, about 15-20 s and 2.05 GiB each) |
|---|---|---|
| `mkEmptyEnvironment` | `Nat false, trust 0, modules 0` | the same |
| `importModules #[Init]` (search path: the toolchain's `lib/lean`) | `Nat.add true, modules 653` | stopped at `compacted-region-read`; since slice 5a the same, and the counts of `make test-il-import` agree ([MODULE_FILES.md](MODULE_FILES.md)) |
| `runFrontend "prelude\n#check Type"` | prints `Type : Type 1`, an environment of 0 own constants | stops: internal panic, a task waited for before its promise is resolved |

The first stop of `importModules` was `profileit` (`Lean.profileit`, `time_task.cpp`), which
this part then wrote (`src/bridge/profile.fs`: the function run, as Lean does with the
option `profiler` off; with it on, an internal panic, since Lean's report of the time is not
written). The next stop is the reading of the `.olean` file itself:
`CompactedRegion.read` maps the file's compacted region into memory (`compacted_region`,
`runtime/compact.cpp`), C++ with no Lean source, which the brief leaves unwritten.

`runFrontend` stops before any `.olean` is read: Lean's frontend (`Lean.Language.Lean`)
makes a promise for each snapshot and waits on a task that the elaboration resolves later,
on another thread. The runtime's tasks run at once on the one thread (`src/rt/io.fs`), so
a `Task.map` or a wait on a promise's task not resolved yet cannot run; a faithful
one-thread version needs tasks that wait (a map or bind of an unresolved task run when it
resolves), or part P6's threads.

## What they reach that is not written

A run stops at its first missing word, so the rest of the list is static: the runtime
words not written yet that each function reaches by direct calls in the seeds (a body's
`fap` and `pap`), in depth-first order (204 words are missing in all; `--missing` lists
them). Calls through closures stored at initialisation (the elaborator and attribute
tables) are not direct calls; the last row adds every `[builtin_init]` declaration as a
root to count them in.

| Root | Declarations reached | Missing words reached |
|---|---:|---|
| `Lean.mkEmptyEnvironment` | 72 | none |
| `Lean.importModules` | 543 | `compacted-region-read`, `dynlib-load`, `dynlib-get`, `dynlib-symbol-run-as-init` |
| `Lean.Elab.runFrontend` | 8,302 | 32: `expr-dbg-to-string`, libuv's timers, TCP and address words (19), `windows-get-next-transition`, `compacted-region-save`, `io-get-tid`, `dbg-trace`, `compacted-region-read`, the three `dynlib` words, `run-init`, `eval-const`, `run-mod-init-core` |
| the same and every builtin initialiser | 177,190 | 43: the 32 and `elab-add-decl-without-checking`, `elab-add-decl`, `add-decl`, `kernel-check`, `mk-cases-on`, `sharecommon-quick`, `sharecommon-eq`, `sharecommon-hash`, `state-sharecommon`, `dbg-sleep`, `uv-tcp-shutdown` |

So an elaboration that declares anything reaches the kernel (`add-decl`, `kernel-check`:
the LeanForth kernel's place on the route), `mk-cases-on` (the C++ construction of
`casesOn`), `eval-const` and the initialisers of loaded modules (`run-init`,
`run-mod-init-core`, `dynlib-*`: the interpreter's and the plugins' entry points), and the
`.olean` reader and writer (`compacted-region-read`, `-save`). libuv's words come from the
language server's and `IO.Async`'s code that the frontend reaches, not from elaboration.

## The data an Environment without `.olean` files needs

`importModules` reads one `ModuleData` per module (`Lean/Environment.lean` 109-128) and
`finalizeImport` (2308-2426) builds the environment from them:

- per module: `isModule`, `imports`, `constNames` and `constants` (each `ConstantInfo`,
  the kernel's declarations), `extraConstNames` (the compiler's auxiliary names, for
  `const2ModIdx`) and `entries`, per persistent extension the module's entries;
- its IR part (`irData`: the module's `declMapExt` entries, the IR the interpreter and
  `evalConst` run, which a seed already holds) and, for the module system, the public and
  server parts;
- from those, `const2ModIdx`, the constant map (an `SMap` of every `ConstantInfo`),
  `quotInit`, the header (module names, effective imports; the regions empty without
  `.olean` files), and each extension's state: `setImportedEntries` gives each
  extension its modules' entries and, with `loadExts`, `finalizePersistentExtensions`
  runs each extension's `addImportedFn` over them in module order.

Measured with pinned Lean (`importModules #[Lean]`, `loadExts := false`): 197 persistent
extensions registered, 2,374 modules, 208,149 constants, 334,386 extra names, and
1,809,912 extension entries in 131 extensions; the largest are the compiler's
(`impureSigExt` 382,521, `monoExt` 290,472, `functionSummariesExt` 129,655, `baseExt`
80,726), `exportedAxiomsExt` 153,142, `declMapExt` 102,530, `declRangeExt` 101,279,
`privateConstKindsExt` 85,760, `extraModUses` 80,973, `parserExtension` 44,255,
`reducibilityCore` 41,830 and `declMetaExt` 32,088.

So the input of an environment built without `.olean` files is, for each module, its
`ConstantInfo`s (which LeanForth's kernel store holds from Lean's exports) and its
extension entries and extra names (which no LeanForth file holds today: they would be
dumped from pinned Lean as the IR is, and checked against Lean's own environment), made
into `ModuleData` values and given to `finalizeImport`'s steps; `mkEmptyEnvironment`
already runs as Lean's does. The `.olean` route instead needs `compacted-region-read`, a
reader of Lean's compacted object files.

## Appendix: the probe

`LIBDIR` is the pinned toolchain's `lib/lean` folder.

```lean
import Lean
open Lean

unsafe def io (x : IO String) : String := match unsafeIO x with
  | .ok s => s
  | .error e => s!"error: {e}"

unsafe def emptyEnv (k : Nat) : String := io do
  let env ← mkEmptyEnvironment
  return s!"Nat {(env.find? `Nat).isSome}, trust {env.header.trustLevel.toNat + k}, modules {env.header.moduleNames.size}"

unsafe def importInit (k : Nat) : String := io do
  searchPathRef.set [System.FilePath.mk s!"LIBDIR{if k = 0 then "" else "x"}"]
  let env ← importModules #[{ module := `Init }] {}
  return s!"Nat.add {(env.find? `Nat.add).isSome}, modules {env.header.moduleNames.size}"

unsafe def frontend (k : Nat) (src : String) : String := io do
  enableInitializersExecution
  searchPathRef.set [System.FilePath.mk s!"LIBDIR{if k = 0 then "" else "x"}"]
  let some env ← Elab.runFrontend src {} "Probe.lean" `Probe | return "no environment"
  return s!"constants {env.constants.map₂.toList.length}"
```

The static counts come from a walk over the seeds' `F` bodies (each `fap` and `pap` an
edge, an `E` record's C name the runtime word, by the naming rule of
[RUNTIME.md](RUNTIME.md)), from the three roots and, in the last row, from every
`N builtin` declaration as well.
