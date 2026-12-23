/-
Constants whose initialisers bin/leanforth run cannot complete (the review of slice S1 of
2026-12-19, H1): each initialiser calls dbgSleep, which the seed gives a C name that no runtime word has
(scripts/il_fixtures.py, MISSING: a word that is only not written yet may be written one day), so the
run must stop with status 5 before NAME, as Lean's main stops before user code when an
initialiser fails, never print a value made from a constant that holds none. Each
`-- run: NAME ARG... -- status N` line is a run of `bin/leanforth run --seed
tests/il/fixtures/init-fail.seed NAME ARG...` that must end with status N and print no
result; scripts/il_fixtures.py records what pinned Lean's `#eval` prints (in
init-fail.expected) and dumps this file's seed. A UInt64 constant is read as a raw cell
(the silent wrong value of the review), a Nat one as an object.
-/
def k : UInt64 := dbgSleep 1 fun _ => 42
def kn : Nat := dbgSleep 1 fun _ => 2^70
def useK (n : Nat) : UInt64 := k + n.toUInt64
def useKn (n : Nat) : Nat := kn + n
-- run: useK 5 -- status 5
-- run: useKn 5 -- status 5
