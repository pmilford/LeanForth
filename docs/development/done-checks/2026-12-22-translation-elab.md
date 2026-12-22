MIXED

# Done check: bin/leanforth elab FILE.lean (merge ecb05050), 2026-12-22

Run from a `git archive ecb05050` copy (scratch done-elab/src), GFORTH=gforth-fast, seeds .claude/work/seed-format2,
own files (done-elab/files, outputs done-elab/out), each beside pinned `lean -DElab.async=false`. At most 2 side by
side, nice -n 5, ulimit -u 1200. Load average 12-25 throughout, so times are not quiet-machine times.
Command: `bin/leanforth elab --seeds S --lean-path [MATHLIB:...:]TOOLCHAIN/lib/lean FILE.lean`

## A. "A user can give LeanForth a Lean file that imports nothing, Init or Std and have each declaration checked by its kernel, with the imports it rests on; inductive types, structures, deriving DecidableEq, notation and macros work."
Stage: works end to end.
a01-a13, a04b, a05, t1, t2, d01, d13: status 0, Lean's messages equal. Counts of checked imports printed. 30
theorems (a10) 30 accepted. Empty and comment-only file 0; syntax error 1; missing module 1; missing file 4.
Note: with no --lean-path even a file with no import fails (status 1, "No directory 'Init'").
Note: `elab` is not in `bin/leanforth help` (README.md:88 "lists every command" is false) and `capabilities`
does not mention it either; README does not mention elab.

## B. "A user can prove a theorem in a small file importing Mathlib by simp, omega, ring, linarith or norm_num."
Stage: works end to end.
b01-b06 (group simp, omega, ring, linarith over Q, norm_num primes, set/lattice simp) accepted, 0, 22-58 s; twins
bw1, bw3, bw5 status 1 with Lean's messages; bs (sorry) NOT PROVED, 0.

## C. "Nothing wrong is ever accepted, and exit 0 means no error in Lean's log, all accepted, no refusal of LeanForth's own."
Stage: integrated; second half does not hold. No false statement was accepted as proved.
Held: false theorem 1; false imported module (debug.skipKernelTC) rejected 1 (Lean 0); sorry/axiom in import and
file NOT PROVED 0, 6 with --strict-axioms; debug.skipKernelTC in file refused 1; env rollback and name reuse
(c08, c09, c15) judged against the right constant; addConstAsync constant unusable (c10); forged report lines and
a name with a newline do not forge the report.
DOES NOT HOLD (new): a LeanForth "unsupported" that the file's own code catches gives status 0 and no line in the
report. e17: `#eval` of a def that does `try IO.Process.output {cmd := "echo"} catch e => println e` prints "hi"
under Lean, "caught: unsupported operation (... not supported by the LeanForth runtime)" under LeanForth, exit 0,
"accepted: 2 declarations; refused: 0". Contradicts ELAB.md:89-90 (rule 4).
Known gaps, described truly: 9.4.9t (c18: wrong as written, 0); caught refusal (c12: 0 here, plain lean 1).

## D. "A user can have recursive defs and theorems about them accepted; partial and unsafe prove nothing; #eval prints what Lean prints."
Stage: integrated (the #eval part does not hold); recursion and relaxed mode work end to end.
d01 (structural, well-founded, both mutual) accepted; d02, d11, e18 relaxed unsafe; d03-d10: False or a safe def
resting on unsafe/partial directly, through a second def and through an import: all rejected, 1, as Lean.
Wording: a `partial def f` is printed `f: accepted` (as ELAB.md says), not "relaxed (partial)" as the claim says.
#eval does not print what Lean prints: e14 (IO.Process.output) status 1 vs Lean 0; e16 (dbgTrace) and d14
(dbgTraceIfShared) "runtime word not yet written" then "internal fault; nothing of the file is reported", status 5
vs Lean 0/1; d14's accepted theorem and Lean's other messages are lost.

## D2. "A user is told, with status 2, when a file uses something unsupported."
Stage: integrated; holds for the listed cases only.
module header (n01), unsafe inductive (n02), unsafeCast (n03), IO.Process.exit / forceExit (n04, n05): 2, said.
Does not hold: missing runtime word 5 "internal fault" (e16, d14); refused IO operation 1 (e14); deep recursion in
#eval (n06) 5 (plain lean -D aborts, 134).

## E. "Every sentence and the example of docs/user/ELAB.md are true."
Stage: integrated; not true as written. The example and its five report lines match exactly; `3 * n` gives 1.
- ELAB.md:68 "#eval runs, and prints what Lean prints": false for e14, e16, d14, e17. Corrected: "prints what Lean
  prints where LeanForth has the runtime words it needs; starting a process is not supported, and some functions
  (dbgTrace) stop the run with status 5".
- ELAB.md:6-8 "Not supported yet: ... such a file ends with status 2": list incomplete; add the two above, their
  statuses 1 and 5.
- ELAB.md:89-90 (rule 4): false when the file catches the exception (e17). Corrected: "... except a runtime
  operation LeanForth lacks, when the file's own code catches its error: status 0, and the report does not say so".
- ELAB.md:52-53 "--json: ... and a last one with the counts and the status": false when the run stops (n04, e16
  with --json print only plain `error:` text lines, no JSON object).
- ELAB.md:115-116 "A declaration that does not elaborate, whose error the file itself drops (#guard_msgs (drop
  error) in), never reaches the kernel and leaves no trace": false. c17: `#guard_msgs (drop error) in theorem
  dropped : (1:Nat) = 2 := rfl` is listed "dropped: accepted; NOT PROVED: depends on sorryAx", a later theorem uses
  it, status 0. Corrected: "... Lean then adds it with sorry: it is listed, NOT PROVED (status 0, 6 with
  --strict-axioms)".
- ELAB.md:131 "A small file takes about 10 s and 1 GB": only for simple files (t1 12 s, t2/t3 14-24 s). a05 (Std
  import, three simp theorems) 177 s alone, 1.5 GB; one-line #eval files 101-155 s (e13-e15, 2 side by side);
  import Lean files with run_meta 230-340 s.
Other pages:
- docs/user/RUN.md:168 "until the command elab exists": it exists.
- README.md:88 "bin/leanforth help lists every command": no elab line.
- docs/development/SEED.md:15 "Users install neither Lean nor Python": elab needs a Lean toolchain (seeds and
  --lean-path); this is the goal, not the present.

## Seeds from the pages
Yes, with adaptation: ELAB.md:47-48 points to SEED.md, whose only command is step 3 of "A new Lean version"; with
pinned lean and an own folder it made all three seeds in 273 s with the documented SHA-256 (same as seed-format2).
ELAB.md gives no command of its own.

## Not run
Status 3 (resource limit), malformed import (status 4), a constant added without the kernel (status 2: no way found
from a user file), Gforth 0.7.3/gforth checking engine, `make test-elab`, suites, CI, review logs, coverage, the
ELAB.md Mathlib timing table row by row, memory per Mathlib file. So no claim is marked "done".
