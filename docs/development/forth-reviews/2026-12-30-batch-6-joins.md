# Review of the joins of batch 6 (tr-batch-6 at 1a1c20a78)

Range: `482be63d0..1a1c20a78`, of it the seven merge commits 43f938cb3, 7bef8d783, 8223b6f46, 783751bdf, 0797ebf24, c374346da, 1a1c20a78
(remerge diffs) and the commits 5bd5d236e, f61c63f77, e4b4b2251, 46f81f4d5, 140b9d4b1, ce674fb26, 5d107cd2e, 4b417b599, d65ffafc3, cc6667a23
(the last asked for during the review). Reviewer: independent Forth reviewer (AI, Opus 5.6), 2026-12-30. The code of the five branches was not reviewed again.

**Verdict: NO-GO until 1, 2 and 3 are repaired** (each a few lines; for 1 a repair was tried). Findings: 1 high, 2 medium, 6 low.
No false theorem with status 0 was found. The ten commits themselves are right: findings 1, 2 and 5 lie in branches that they join, 3 and 9 in 0797ebf24, 4 and 6 in 5bd5d236e.

Verdict for the log: 5bd5d236e GO with findings 4 and 6 (low) open; f61c63f77, 4b417b599, 5d107cd2e and cc6667a23 GO, 0 open.

## Findings

### 1. HIGH. A run that stops early calls declarations accepted over a module file that changed
`src/cli/elab.fs:1498` (`partial?`), `:1533` (`.stop`). `report`, `errors` and `accepted-all` ask `?files-unchanged`; `.stop` does not. A stopped run with
status 2 tells what the kernel took until then (`stopped-ones`), so
- a file that ends its own process after a mapped module file changed gets `accepted`, and **no word about the change**;
- a file with an error of Lean's gets "nothing counts, run again" and right below it `accepted`.

Reproduction (gforth-fast, `elab --no-kept`): `N.olean` by pinned Lean from `def aNum : Nat := 5`; `seven/N.olean` the same with 7; wait 4 s; then

    import N
    #eval show IO Unit from do
      let t ← IO.FS.readBinFile ".../seven/N.olean"; IO.FS.writeBinFile ".../N.olean" t
    theorem c : aNum = 7 := rfl
    #eval (IO.Process.exit 0 : IO Unit)

    {"declaration":"c","verdict":"accepted","proved":true,"axioms":[],"importedConstants":14}
    {..."stopped":"the file ended the process itself",..."accepted":1,..."status":2}

The N that the run opened says 5. The status is 2, not 0, but a tool that counts `"proved":true` or `accepted` counts it. It breaks ADR 0038, point 3
("Each process that is about to report asks again ... nothing counts") and ELAB.md:479. `main` maps nothing, so the batch brings it. Not so with `--kept`, `--all`
and `--final` (ran: no such line).
A third form (ran, with a `touch` planted between the two questions): a change after the first question leaves `"accepted":1` in the record that says `stopped ... nothing counts`.

Repair, tried in a private copy (both files above then have no such line and count 0; a file that only ends its process is as before):

    : partial? ( n -- flag )
      exit-undecided = kss-open? and  el el-module @ no-errors? or 0= and
      regions-same? and ;
    \ in .stop:
      dup exit-undecided <> regions-same? 0= or if uncounted then  dup cli-code!  .why

Also say it when the run stopped for another reason: in `stopped`, before `.stop`, add "; and a module file changed on the disk while it was in use: nothing counts" to
`el-why` (as `?session-stopped` does). `tests/cli/elab.fs:1097` counts how often the question is asked and needs its new number. Add the file above to `tests/elab/elab_mapped.py`
(all its files end without an error) and a planted fault for each of the two lines.

### 2. MEDIUM. The text report of a list does not say that module files were believed, nor that the kept file was not used
`src/cli/elab-all.fs`, `t-all` / `.over-kept` / `j-believed`. `elab --kept --all LIST` over a kept file with the list of good module files, one file `theorem g3 : (1:Nat) = 1 := rfl` (ran):
644 modules were not looked at, and the text report has no `development run` line at all, status 0. ADR 0039 C13: "Whenever a part was believed ... the report says". The JSON has it
in each file's record (`modulesBelieved`), not in the list's own.
Likewise ELAB.md:318 promises one line `kept proofs not used: ...`; for a list the text is silent, and in JSON only files checked before the first rows came have `keptNotUsed` (ran: g1 yes, g2 no).
Repair, in the list's own process, which knows both:

    : .parts-believed ( -- )
      not-walked over 0= if 2drop exit then
      ." development run: " swap .decimal ."  of " mp-modules .decimal
      ."  modules were found good by an earlier run (oldest: " day>text type
      ." ) and not looked at again. For the final check: elab --final --all LIST" cr ;

after `.over-kept` in `t-all`, `j-parts` in `j-believed` (and the list's schema), and the reason of `kept-taken` kept in `kr` for one line of the list's report.

### 3. MEDIUM. `docs/development/LIBRARY_WORDS.md` is stale through a join
0797ebf24 took the second `sha-digest=` out of `src/lib/sha256.fs` but left it in the index. `python3 scripts/lib-index.py --check`: "is stale"; current on `main` and on the four branch
heads tried. `make test` runs it (Makefile:202) and will fail. Repair: `python3 scripts/lib-index.py --write` (one line goes).

### 4. LOW. `build` refused for other seeds leaves NEW-DIR behind
`src/cli/build.fs:491`: `dir-made` comes before `?build-seeds`. Ran: status 4, the empty folder stays, and the same command with the right seeds is then refused, "there is something already". The
same holds for seeds that cannot be read. BUILD.md says "nothing is made". Repair: take the empty folder away in `build-stopped` when no module was judged, or say it in BUILD.md. BUILD.md's
paragraph "Status" should also name other seeds under 4, and that with own seeds the status is 0.

### 5. LOW. A test of the join is empty: whether `warm` maps
`tests/cli/elab.fs:2142`. The runs included above it leave `regions-map` true, so with `true regions-map` taken out of `src/cli/warm.fs:359` all of the file passes (ran). The planted
fault `warm-reads` writes `false regions-map` and is caught; a missing line is not. Repair (ran: then caught, and passes without the fault): begin the test with `false regions-map`.

### 6. LOW. `schemas/build-0.1.schema.json` does not hold the rule for own seeds
A last line with `"seeds":"own"` and `"accepted":2`, or without `acceptedWithSeeds`, is valid (ran). `elab-report-0.1.schema.json:134` has the condition; copy it.

### 7. LOW. `build` does not ask for the lock of ADR 0039
C2 names `--final`, `check` and `warm`; `build` came later. Today nothing can be believed there (answer b), and `check_believing.py` guards the source. Still `?all-looked-at` costs nothing: put
it into `?given` (`src/cli/build.fs`), before a module is given out, and `build` into C2, with a planted fault.

### 8. LOW. A private word hides a public one
`refusal-text` is public in `src/bridge/add-decl.fs:125` and private, with another meaning, in `src/bridge/built.fs:195`. Harmless now, as built.fs is loaded last; recheck.fs, units.fs or
elab.fs loaded after it would take the wrong one. Same kind as `part-asked`, which the join renamed. Rename built.fs's: `first-refusal`.

### 9. LOW. Comment
`src/rt/region.fs:151-160`: say at `placed?` that a part from memory has no object map and so is always walked. Two joined branches meet there and only NOTES.md says it.
(With `placed?` taken out of `known?`, `tests/rt/region-mapped.fs` fails: covered.)

## Answers
**a. A kept file of another LeanForth.** Nothing of it is believed, proofs or list. Lines: `sections-used`, `kept-part` (0 while there is a reason), `rows-joined`; `joined-out` lets its rows go
before writing. Ran, one file named by LEANFORTH_KEPT, sums compared: another source (one comment changed) and own seeds: checked from nothing, JSON says "another LeanForth, or other seeds, wrote
its file", then the file is **replaced** by this run's. Without LEANFORTH_KEPT each LeanForth has a name of its own. `--separate`: no kept file is read or written (sum and time unchanged), and
`--separate --kept` is refused, status 4. In the text report of a list nothing says it: finding 2.

**b. `build`.** Uses neither: `known-good!` is set by `modules-begun` alone, `regions-map` by `elab-cli` and `warm-options` alone, and `build-run` calls none. Ran: `--kept`, `--final`, `--closed`: status 4;
the file named by LEANFORTH_KEPT unchanged; 0 files mapped (counted by a planted line). A file inside runs in a copy where only kept regions are read (`regions-only-kept`). It should ask the lock:
finding 7. A module file made a moment ago is known only by the SHA-256 of its bytes and those before it. Ran: `Two` built, used twice, then built again with another proof of the same theorem: the new one was walked
(1 of 2 believed), its axiom told; the old folder was right again after it.

**c. Ways round.** None found. Mapped files counted: `--no-kept`, `--kept`, `convert` 3265; `warm` 1960; `--final`, `--final --all`, `--final --jobs 2`, `build` 0. `check --session`: 0 seen in its
memory map (I ended it after two minutes). `--final` with `--kept` is refused; `--separate` starts files without `--kept`. Environment: LEANFORTH_KEPT only names the file, LEANFORTH_LAUNCHER is set
anew by the launcher (read). `warm` with a list there: no `modulesBelieved`. *The premise needs a word:* by ADR 0038 plain runs, `convert` and `warm` map too; only the list is for `--kept` alone.

**d. Seeds.** `build` with other seeds: status 4, `"seeds":"other"`, no `accepted`. With own seeds: `OWN SEEDS`, `accepted with own seeds`, `"accepted":0,"acceptedWithSeeds":2`, status 0. `elab --all --kept` with
other seeds: `accepted with other seeds`, 6; with own seeds `accepted` 0, status 0 (`status0` counts these files, as ADR 0040 has it for own seeds). No bare "accepted" found. The rule of 5bd5d236e is sound: the comparison
is before any file runs, an uncompared run ends with 5. Told right in BUILD.md and ADR 0040 but for findings 4 and 6.

**e. The digest.** All in it. `--rested-on` has the same list of LeanForth's own files (`rested-own`): each of parts-known, region-map, folder-closed, build, seed-pins, good-parts, built, ways, second-proofs, kept-run,
asm and region is there. Of the batch's files under `src/` not there: README.md, cli/leanforth.fs, cli/library.fs, il/index-make.fs, which `elab` does not load. The seeds are in the digest itself, not only in the rows' keys as NOTES.md says.

**f. Order.** `report`: seeds, list, files, then the first line: right. `errors` asks again: right. `accepted-all`: the writer asks by itself before it places a file (ran: "not written: a module file changed"), so `?written`
before the last question is no fault. What is missing is `.stop`: finding 1. `read-parts`: a part from memory has the header check, the views and the whole walk; `placed?` is false for it, so it is neither asked for nor noted.

**g. Names and doubles.** 26 names are defined in more places than on `main` (counted from the source). In the same search order and with another meaning only `refusal-text` matters (finding 8).
Doubles: `regions-same?` stays "always true" after `tests/cli/elab.fs:1102`; no later test there needs the real one. `start-ended` stays replaced, with a comment that says so. State left behind makes one test empty: finding 5.

## Reuse
Searched: `check-duplicates.py` (194 groups, none new), `check-lib-callers.py` (none without a caller), `check-layers.py`, LIBRARY_WORDS.md, `grep` over `src/` for each name defined twice. The joins and the ten commits
write no general helper of their own: 5bd5d236e uses `seeds-option`, `?seeds-compared`, `.seeds-said`, `accepted-text`; 5d107cd2e uses slab.fs and `any?`. The double `sha-digest=` is gone. Nothing blocking.

## Forth style
`forth-metrics.py` on build, elab, elab-all, folder-closed, region, process: 1233 words, 59 % of one or two lines, 39 % of three to five, 1 longer (`planning-ended`, 7 lines, not of these commits), none over ten. Re-entrancy: no new
module-level state; `sf-shuts` is in the context record `sf`, written by `folder-held` before any file runs. No style finding.

## What was run
Gforth 1.0.2 (gforth-fast), private clones at 1a1c20a78, seeds of `.claude/work/seed-format2` and a copy with one word of init.seed changed. About 60 whole runs of elab, build, warm and convert. All 8924 planted faults:
each text is found exactly once. My own faults, with a control that passes. On `tests/cli/elab.fs` caught: --final maps; the writer does not ask; own seeds called accepted; the last question gone. Passed there, caught by
`tests/cli/elab-kept.fs` (tried together, so only the first is shown): rows kept over changed files; warm believes the list. Passed: warm without its line (5); the report begun before the three questions, which changes no verdict.
**Not run:** plain gforth and 0.7.3 for these probes, the tier, the focused suites, Mathlib, a comparison with pinned Lean beyond the module files made for the probes, the repairs of 2 to 9 but for 5. My repair of 1 needs the tests named there.

# Second look (tr-batch-6, 1a1c20a78..73be63ee1; read also: 73be63ee1..a38d1c7e1, src only)

**There is a second hole of the same kind. Verdict: NO-GO for mapped module files; switch the mapping off in this batch.** The list of ADR 0039 needs it and goes with it. The rest of the batch: GO once finding 10 is dealt with so; 11 and 12 are low. Findings open: 1 high, 0 medium, 2 low.

### 10. HIGH. A mapped module file can change without a new time of change, by an ordinary user, and the run ends with status 0
`src/rt/region-map.fs:145` (`regions-same?`) and `src/lib/process.fs:465` (`stat-unchanged?`) rest on ctime. ext4's ioctl `EXT4_IOC_MOVE_EXT` (0xC028660F, what e4defrag uses) swaps the blocks of two files. It needs only the right to write both files. The file given as *donor* gets other blocks; its number, size, mtime **and ctime stay**. Pages that are not in the cache at that moment are then read from the new blocks.

Reproduction (Linux 6.18 WSL2, ext4, no root; gforth-fast):
- `A.lean`: `def aNum : Nat := 0x` and 400000 times `f`. `A.olean` made by pinned Lean, written page by page, 4 s old.
- `wait.lean`: `import A`; an `#eval` that writes the file `reached` and waits for `done`; `theorem c2 : (aNum >>> 800000) % 2 = 0 := rfl`. This is false of the module that was opened: pinned Lean and an undisturbed `elab` refuse it.
- At `reached` another program calls `posix_fadvise(DONTNEED)`, then the ioctl with a file of its own as original and `A.olean` as donor, blocks 20 to 29, then makes `done`.

| Way | Result |
|---|---|
| `--no-kept` (2 of 2), `--no-kept --json`, `--no-kept --all` | **`c2: accepted`, `"proved":true,"accepted":1`, status 0**. The file's number, size, mtime and ctime are as before, 40960 bytes are other |
| `--final` | right: refused, status 1, though the file on the disk had changed |
| `--kept` | refused, status 1, and the file read as unchanged (3 tries): a mapped page in the cache is not replaced, and the hashing had fetched them all |

When the file had been written in one piece, or when a theorem before the change had used the number, nothing changed either: the pages were in the cache.
Not shown: `False` accepted. It needs a page that is read, thrown out of memory and read again (a clean mapped page can be, when memory is short); I had no way to force that here (no user session of systemd for a memory group). For the same reason `--kept` is not shown to be safe.

It takes intent, no accident: e4defrag itself gives the file as original, and the bytes stay. But ADR 0038 says "Found" and "only ... the administrator's right can hide it". Both are false, and code in a checked file can start such a program.
Repair: `false regions-map` for `elab`, `convert` and `warm` (files are read into own memory as before; each byte is then read once, as with `--final`), the tests and pages accordingly. Correct ADR 0038, lines 27 and 30, `docs/user/ELAB.md` ("the system's own time of the change stays"), `src/lib/process.fs:71` and ADR 0039, line 82 ("True"). ctime alone cannot carry this; remembered sums (ADR 0039, last section) would rest on it too.

### 11. LOW. Lines that were told are not taken back one by one
A change between the first question and the last leaves `g1: accepted` or `{"declaration":"g1","verdict":"accepted","proved":true}` out, then "nothing counts", `"accepted":0`, status 2 (form 3 below). A program that reads line by line and stops there is misled, also when the process is killed in between. Say in `docs/user/ELAB.md` and the schema that a declaration's line counts only with the summary's status, or tell all after the last question.

### 12. LOW. `convert` writes its text over a changed import
With the change in the file and its own end: status 2, "nothing counts", yet `out/c.lf` is written with no word of it in the text; `-o` for a module file refuses. No verdict lies in it. Say it in the manual, or refuse as `-o` does.

## 1. Every way a run ends
No way found that skips the question. Finding 1 is repaired: forms 1 and 2 end with "nothing counts", nothing accepted, counts 0, status 2. Form 3 (change planted in `accepted-all`): counts 0, status 2, no module file, but the line of finding 11.
Ran, each over an import changed by the file itself, none telling `accepted`, `proved` or a count: `--no-kept` with exit (text, `--json`, `--times`), with an error, `--trust-imports`, `--packed` (file's own end), `--all` with `--jobs 2` (text, JSON, `--kept`), `--separate`, `convert` (own end, exit), `warm` (attempt, and the next answers: `imports-changed`), and SIGTERM, SIGINT, SIGXCPU, SIGSEGV, SIGBUS to all its Gforth processes (status 5). In the list with `--separate` a second file that does not import N was accepted, rightly.
The table of ADR 0038 is right for these. Missing in it: `convert`, `warm`, `--separate`, `--packed`, `--trust-imports`, and the lines already told (finding 11). Not run by me: memory limit, a broken lease in a run, `--compare`, a dying helper alone, `--packed` with an early exit (read: `.own-short` tells its count after `.stop`).

## 2. Changed and put back
Not always noticed: finding 10. Found by ctime, ten ways tried on a file of mine: renamed away and back (with and without another file between), a hard link made after or before, a mapping written after ours (synced or not), `cp -p` onto it, a copy with its times renamed over it, `touch -d`, a direct write. A second write through an *old* mapping gives no new ctime (seen); the lease refuses such a file. Not tried: a bind mount or overlay, a write racing with the lease, a step of the clock.

## Other answers
- 2 (list report), 4 (build folder), 5 (warm test), 6 (schemas), 8 (`first-refusal`), 9: read, right. 3: `lib-index.py --check` is current.
- 7: `?given` now asks `?all-looked-at`: right.
- My faults on `tests/cli/elab.fs` (control passes): `el-moved` not kept, caught; `uncounted` left out of `told-until-then`, caught; `?files-said` after `?uncounted` in `.stop`, **not caught**. I found no case in which that order changes an answer.
- The planted faults of `tr-batch-6.toml` for the new lines were read, not run.

## Reuse
Searched: check-duplicates (194 groups, none new), check-lib-callers, check-layers: pass. The new words are of `elab`'s report only; none repeats a library word. No new module-level state: `el-moved` is a field of the context record.

## Forth style
forth-metrics on elab.fs, elab-all.fs, build.fs, built.fs: 995 words, 1 longer than five lines (`planning-ended`, 7, not of this commit), 1 without a stack comment. No finding.

**Run on:** gforth-fast 1.0.2 alone, for the probes and for `tests/cli/elab.fs` four times. **Not run:** 0.7.3, the tier, `elab_mapped.py`, Mathlib, the other changed test files.

## Script of finding 10
Run as `X=FOLDER python3 hole.py "" --no-kept`, with a clone in `$X/c`, `A.good` (the module file of `A.lean`) in `$X/p`, and LEAN_PATH with `$X/p`.
```python
import os,sys,fcntl,struct,time,subprocess
sys.path.insert(0,'..')
X=os.environ['X']; P=X+'/p/'
def zero_blocks(victim,start,n):
    orig=P+'donor'; open(orig,'wb').write(b'x'*os.stat(victim).st_size)
    a=os.open(orig,os.O_RDWR); b=os.open(victim,os.O_RDWR); os.fsync(a); os.fsync(b)
    os.posix_fadvise(b,0,0,os.POSIX_FADV_DONTNEED)
    arg=bytearray(struct.pack('=IIQQQQ',0,b,start,start,n,0)); fcntl.ioctl(a,0xC028660F,arg)
    os.close(a); os.posix_fadvise(b,0,0,os.POSIX_FADV_DONTNEED); os.close(b); return struct.unpack('=IIQQQQ',arg)[5]
def st(f): s=os.stat(f); return (s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
v=P+'A.olean'
for f in ('reached','done'):
    if os.path.exists(P+f): os.unlink(P+f)
g0=open(P+'A.good','rb').read()
if os.path.exists(v): os.unlink(v)
f=os.open(v,os.O_CREAT|os.O_RDWR,0o644)
for i in range(0,len(g0),4096): os.pwrite(f,g0[i:i+4096],i)
os.fsync(f); os.close(f); time.sleep(4)
s=st(v)
end=sys.argv[1] if len(sys.argv)>1 else ''
open(P+'wait.lean','w').write(f'''import A
#eval show IO Unit from do
  IO.FS.writeFile "{P}reached" ""
  for _ in [0:600] do
    unless (← System.FilePath.pathExists "{P}done") do IO.sleep 100
theorem c2 : (aNum >>> 800000) % 2 = 0 := rfl
{end}
''')
run=subprocess.Popen([X+'/c/bin/leanforth','elab',*sys.argv[2:],'wait.lean'],cwd=P,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
while not os.path.exists(P+'reached') and run.poll() is None: time.sleep(.05)
print('swapped',zero_blocks(v,20,10)); open(P+'done','w').close()
out=run.communicate()[0]; print(out[-1500:]); print('status',run.returncode)
d=open(v,'rb').read(); g=open(P+'A.good','rb').read()
print('record same',st(v)==s,'| bytes changed',sum(x!=y for x,y in zip(d,g)))
```

# Third look (tr-batch-6, 73be63ee1..8672033e1: 7b8aec56b, a38d1c7e1, 8672033e1)

**Verdict: GO.** No wrong answer found. Findings open: 0 high, 0 medium, 3 low (13 to 15). Finding 10 is closed. 11 and 12 cannot occur any more: no file is mapped, so `maps-changed` is never set and `regions-same?` is always true; `convert` writes what it read.

### 13. LOW. ADR 0038 names a remedy that does not hold
Line 12: "What would hold: ... a hash of the pages after the last use". A clean mapped page can be thrown out and read again: blocks exchanged, used, exchanged back give the right hash of bytes that were not used. Line 83 ("the times say the same") is wrong since finding 10. By reasoning, not run. Repair: leave only bytes in our own memory as what holds, and strike "the times say the same". The next design would start from this.

### 14. LOW, also on `main`. Way 2 of `src/lib/file-sums.fs` rests on the same times
Where the system has no hash of its own, `sha256sum` reads each file a second time, and `stat-unchanged?` (line 163) alone says that it was the same file. An exchange of blocks between the two reads would put a kept proof under the sum of other bytes. `--final` believes no kept proof. By reading, not run; this machine takes way 1. ADR 0039, line 82, knows that the sentence in lines 13 and 14 is to be corrected, but only for remembered sums. Repair: a plan row; way 3 in place of way 2 for `--kept`, or the limit written down; correct the sentence.

### 15. LOW. `exchanged` in `tests/elab/elab_mapped.py` can pass without testing
When no block was exchanged it prints "SKIPPED, not possible on this file system" and passes, for all ways too (a TMPDIR that is not ext4). With mapping planted on, `--kept` and `--final` were skipped with that text on ext4, where the reason was pages in the cache. Repair: say the true reason, and fail on ext4 when no way at all was exchanged.

## 1. Can a file still be mapped, or go without a look?
No way found.
- By reading: `file-mapped` is called by `region-map.fs` alone, `map-made` by `region.fs` after `maps?`; `maps-wanted` is 0 in a new context and set by `regions-map` alone, which only `elab.fs` and `warm.fs` name, after `false`. No option or variable is read for it. `known?` needs `placed?`, that is a mapped file, before the list is asked.
- Ran in a copy that counts both (with `true` planted: 3265 mapped, 1935 not looked at, so the counter works). **0 and 0** in: `elab`, `--no-kept`, `--kept`, `--kept --all --jobs 2`, `--kept --json --all`, `--no-kept --all`, `--separate --all`, `--trust-imports`, `-o`, `--final`, `convert`, `warm`, and with an invented `LEANFORTH_MAP=1`. The kept file given held a list made by a mapping copy with the same digest (planted). `build` and `check --session` were 0 at the first look and name none of the words.
- Finding 10 again, by `exchanged` alone: as the branch is, refused in all five ways, blocks exchanged each time. With `true regions-map` planted in `elab.fs` it **fails** for `--no-kept`, `--no-kept --json` and `--no-kept --all` (`big: accepted`).

## 2. The guard and the unit tests
Good enough. Planted `true` in `elab.fs` and in `warm.fs`: `check_believing.py` and `tests/cli/elab.fs` (`with-maps`, `no-file`) each catch both. `maps?` made to ignore the flag in `region-map.fs`: the guard does not see it (that file is left out, as its text says), `tests/cli/elab.fs` fails. The guard's own test passes. It runs in the Makefile and in `pre-tier.sh`.

## 3. The documents
ELAB, WARM, MODULE_FILES, PROJECT_PROGRESS, PLAN_DRAFT, the schemas, ADR 0039 and docs/README.md are right and promise no gain; the measured gains in the ADRs are marked as not had. ADR 0038 but for finding 13.

## 4. What is left of it in a run
An older list in a kept file is not used, not said and not harmful: the second run believed its 42 kept proofs, the report had no word of modules, and the file stayed the same byte for byte. (It stays in the file; a real older file has another digest and is refused whole.) Cost, by reading: two fetches for each part, and with `--kept` a list of the big numbers' places; not measured.

## Reuse and Forth style
No new word in `src`; no new module-level state. check-duplicates, check-lib-callers, check-layers and `lib-index.py --check` pass. `?room` in place of the same phrase by hand in `region.fs`: right.

**Run on:** gforth-fast 1.0.2. `tests/cli/elab.fs` as it is (passes) and with three faults. **Not run:** plain gforth, 0.7.3, the tier, `elab_checked.py`, the rest of `elab_mapped.py`, Mathlib.

# Fourth look (71fb82c99; its src changes since 8672033e1 are comments otherwise)

**Verdict: GO once finding 16 is repaired (one line in a ratchet, no code).** The repair is right: no wrong or contradicting report found, and nothing that is believed changes. Open: 0 high, 1 medium, 3 low.

### 16. MEDIUM. `scripts/check-duplicates.py` fails at this commit
Exit 1; at its parent it passes. `src/cli/elab-all.fs:963` `.all-checked` (six words in a row without an argument) has the shape of group `ca3a2c479aab`, whose record in `tests/ratchets/duplicates-baseline.ratchet:1724` does not list it. No real duplicate: add the member (copies 5 to 6), its reason ("a shape, no copy to extract") fits. The Makefile (line 257) and `scripts/pre-tier.sh` run this check.

### 17. LOW. No test sees that `keeping-off` sets the list's reason
Planted in `keeping-off`: `kept-off` in place of `rows-unread`. `tests/cli/elab-kept.fs` passes, and by reading a list would then lose what it said before this commit (LeanForth's source changed, no folder, no memory). Repair: in the case at line 129 ask `unread-why` too, and plant that fault.

### 18. LOW. A late `keeping-off` would tell a wrong reason
`?rows-saved` calls `keeping-ended` in the middle of a list. Its `?files-as-read` could then put "a module file changed while it was in use" into `unread-why` after proofs of an earlier run were used. It cannot happen while the mapping is off (`regions-same?` is always true). Repair now or with the mapping: `keeping-ended` sets `kr-not-kept` and `kr-known` alone. By reading.

### 19. LOW, style. One phrase twice, and a dead field
`dup if s" keptNotUsed" j-text else 2drop then` stands in `j-not-kept` (`elab.fs:1201`) and `j-believed` (`elab-all.fs:973`):
```forth
: j-why-unused ( c-addr u -- ) dup if s" keptNotUsed" j-text else 2drop then ;
: j-not-kept ( -- ) kept-why j-why-unused ;      \ and in j-believed: unread-why j-why-unused
```
`kr-why` (`kept-run.fs:50`, "else why not") is named nowhere else: take it out, or use it for `kr-unread`.

## The questions
**The reason in each way** (ran, text or JSON, three files with `omega`):

| Way | The list says |
|---|---|
| sound store | nothing; three files over kept proofs |
| damaged store, own rows follow (default jobs as text, `--jobs 1` as JSON) | "its file is damaged", and 2 files over kept proofs |
| damaged, `--jobs 3` (no file had rows yet) | the same reason, no `filesOverKept` |
| damaged, a list without imported proofs | the reason, and "no checked proof is kept: no proof of an imported theorem was checked" |
| empty store file | "its file is damaged" (as ELAB.md says) |
| another LeanForth's store | "another LeanForth, or other seeds, wrote its file" |
| a store that others can write | its own reason; the new file is mode 600 |
| keeping switched off early (source just changed) | the reason, and the same after "no checked proof is kept" |
| `--no-kept`, `--separate`, `--all` without a switch | nothing; `--kept --separate`: status 4 |
| the next run after a damaged store | nothing; proofs believed |
| one file, damaged | "kept proofs not used: its file is damaged", as before |

**Contradictions: none.** `.unread` speaks of earlier runs, `.over-kept` of proofs "checked before", which here are this run's. With `--json` a file begun before the first rows has `keptNotUsed`, a later one `importedKept`: each right for that file, and the schema says so of the list. `libraryKept` beside `keptNotUsed` did not come up; by reading it would mean this run's rows.
**Only what is told:** `rows-unread` does what `kept-off` did and notes the text. `unread-why` is read by `.unread` and `j-believed` alone; `kept-on?`, `kept-why`, `kept-any?` and the rows are as they were.
**Good Forth:** yes, but for 19: short words, a named field in the context record, no new module-level state. The texts are literals or Strings never freed, so the noted address stays good.

My faults on `tests/cli/elab-kept.fs` (as it is: passes): list's text by `t-not-kept`, caught; list's JSON by `j-not-kept`, caught; `keeping-off`, not caught (17). The commit's own planted fault was read, not run.

**Reuse:** searched `kept-off`, `kept-why` and the reasons' texts in `src`; check-duplicates fails (16), check-lib-callers, check-layers and check-forth-quality pass. **Metrics** (kept-run.fs, elab-all.fs): 319 words, 1 over five lines (`planning-ended`, not of this commit), none without a stack comment.
**Run on:** gforth-fast 1.0.2. **Not run:** 0.7.3, the tier, `elab_kept.py`, a store on a full disk, no HOME with `--kept`.

# Fifth look (71fb82c99..5db8359b6, src and the tests that belong to it)

**Verdict: GO.** Open: 0 high, 0 medium, 1 low (20). Findings 16, 17 and 19 are closed; 18 is told in plan row 9.4.9zzzt.

### 20. LOW. `test_elab_listed` does not compare the options that must be given
It finds options after `[` or `| ` only, so `--source DIR -o NEW-DIR` of `build` is not seen: `--source` taken out of the usage line or of the help, the test passes (both tried). Repair: compare them too, for example `self.assertIn("--source DIR -o NEW-DIR MODULE", text)` for both texts of `build`. It need not hold up the full run.

**The test otherwise.** As it is: passes. An option taken out on one side is caught, for both commands and both sides: `--free`, `--own-seeds` (after `| `), `--times`, `--no-kept`; a misspelt `--limit` in the help too. It compares two texts, not what the options' words take; by reading, every option in `build`'s usage has its word, and COMMAND_LINE.md and BUILD.md name the same ones.
**The code.** `j-why-unused` is the factoring proposed, used in both places; `kr-why` is gone and was named nowhere. `cli-build-form.` and `cli-build-usage.` are plain and like `cli-elab-form.`. Nothing that is believed changes.
**The planted fault** keeping-off-unread-unsaid: `tests/cli/elab-kept.fs` passes without it and fails with it. All 4871 faults of `faults.toml` and `faults.d/tr-*.toml` find their text exactly once.
**Reuse:** check-duplicates, check-lib-callers, check-layers, check-forth-quality and `lib-index.py --check` pass.
**Run on:** gforth-fast 1.0.2 (the help test: the GFORTH of env.sh). **Not run:** 0.7.3, the tier, `elab_kept.py`.
