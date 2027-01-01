# ADR 0040: the seeds that LeanForth knows

Approval status: accepted 2026-12-30, gate: compiler assumptions (whose compiled code of Lean reads the text), [OWNER_DECISIONS.md](../project/OWNER_DECISIONS.md) section "Batch six: the protection of the start files, `leanforth build`, the repair of the kept proofs, the faster code generator (2026-12-30)": the merge once the full tests of the batch are clean. Building it on a branch of its own (tr-seed-pin) was the owner's yes of the same morning: the hashes are always compared, `--final` refuses other seeds, other runs go on and say so in the text report and the JSON, own seeds are named by an option.

## Context
Lean's own code reads the Lean file and tells the kernel what each theorem says. That code is in three files, the seeds ([SEED.md](../development/SEED.md)). The kernel checks what it is told and nothing else. With ONE word of `init.seed` changed (`str Ne` to `str Eq`, line 50163, the same size) the file

    theorem t : (1 : Nat) ≠ 1 := rfl

was "accepted; axioms: none", status 0, in every mode, `--final` too: the kernel was given `1 = 1`. LeanForth knows the SHA-256 of the one right index beside the seeds ([ADR 0036](0036-seed-index.md)), but not that of the seeds.

## Decision
1. **Where the hashes are.** In LeanForth's own source, one small file, `src/il/seed-pins.fs`: the SHA-256 of `init.seed`, `std.seed` and `lean.seed`, and that of the index (moved there from `seed-index.fs`). Nothing beside the seeds and no option can name others.
2. **Who changes them.** Whoever moves LeanForth to another Lean or changes `scripts/dump_ir.lean`, in the commit that does it (SEED.md, "A new Lean version"). `scripts/make-seeds.sh` prints the hashes of seeds that are not the known ones. The seeds are the same bytes on every machine, so the change can be checked by making them again. A run never changes a hash.
3. **What is compared is what is used.** A seed is now read from the disk once. The bytes in memory are hashed, compared, and only then read as records; the bodies come from the same bytes later. Until now the whole reading took the records (initialisers, externs, exported names) from a first reading and hashed a second one, so a file changed in between could pass. A file that is written over later changes nothing of the run.
4. **Every run of `elab`, `convert` and `warm` compares**, by the index or whole, whatever the other options. There is no switch against it. A seed that is not the known one is one of two things:
   - *own seeds*: the user named the folder with `--own-seeds DIR` (in place of `--seeds DIR`);
   - *other seeds*: nobody said so.
5. **What such a run says.** It goes on, with the same checks. The text report begins with `OWN SEEDS` or `OTHER SEEDS` and what that means. No line says a bare `accepted`: it is `accepted with own seeds` or `accepted with other seeds`. In the JSON each report has `"seeds"`: `known`, `own`, `other`, or `not read` (the run stopped before); the verdict of a declaration has the same words as the text, and its `proved` is false, as with `--trust-imports`; the count `accepted` is 0 and `acceptedWithSeeds` has the number. `known` is said only when all three were compared. So a tool that counts `"accepted"` or `"proved": true` counts nothing. A verdict in a run that compared nothing is refused as an internal fault.
6. **`--final` takes the known seeds only.** Others are refused before a record of them is read, status 4, with the name of the seed. **`--final` with `--own-seeds` is refused too**, whatever the seeds are. *Recommendation, built so:* a final run is what one shows to others, and its report must not depend on a folder that only its author knows. Who has made seeds for another Lean puts their hashes into the source; then they are the known ones, and the list of `--rested-on` shows the changed source. *(Said more clearly on 2026-12-31: this is the `--final` of `elab`. That of `build` means another thing: no record of an earlier run is believed. It takes `--own-seeds`, says so in its report, and reads by the index; [BUILD](../user/BUILD.md).)*

| Run | What it does |
|---|---|
| `elab`, `--no-kept` | compares; hashes for it, about 0.2 s |
| by the index | as before the index is used for the known seeds only; its own marks are compared as well |
| `--kept`, `--jobs N` | the seeds are hashed there already (kept proofs are filed under it); the same hash is compared. Runs with other seeds have a file of kept proofs of their own, as before |
| `--all LIST` | the process that starts the copies reads and compares once; each file's report and the list's say it |
| `--separate` | each file's process compares; the list's report takes the word from theirs. `--own-seeds` is handed on |
| `--final`, `--final --all` | refused, for each file |
| `convert`, `-o FILE.olean` | written as before; the report says it, the written file does not |
| `warm` | compares once at the start; each answer has `"seeds"`, and its status is `accepted-own-seeds` or `accepted-other-seeds`, never `accepted` |
| `run` | does not compare: it runs any seed that is named, and gives no verdict |
| `build` | compares once at the start. With other seeds it makes nothing, status 4, before any file is run: it is there to write module files, and a module file does not say which seeds made it. With `--own-seeds` it goes on, and its report and JSON say so as those of `elab` do |
| `check`, `replay` | read no seeds |

**A folder with more files** is as before: only the four names are looked at. A missing or shortened seed ends the run, status 4; of a shortened one the report also says `other`.

**Without Linux's hash** the seeds are hashed by our own SHA-256: about 3 s, the same answer. On Gforth 0.7.3 the same.

## What this does not protect against
- **A changed LeanForth.** Who can write its source can change the hashes, or the report. The commit, and the list of `--rested-on` compared with another machine's, are for that.
- **Seeds that were wrong when they were pinned**, or a wrong pinned Lean. Two people who make them get the same bytes; nothing more is known of them.
- **Module files (`.olean`) changed on the disk.** What the kernel gets of them it checks, but notations and macros of an import can also change what a text means; `--rested-on` lists their hashes.
- **The code of the file itself and of its imports**, which can change Lean's own environment during the run ([ELAB.md](../user/ELAB.md), "What a file's code can do").

## Words
There already: `span-sha256` (Linux's hash, or ours), `bytes-sum@` (the hash that a listener made), `hex>bytes`, `sha256-hex`, `seed-open-text`, `seed-open-whole`, `index-sum?`, `texts-at`.
New, in the library: `sha-digest=` (moved from `bridge/kept-store.fs`; the comparisons of a digest written out in `src/lib/sections.fs` and `src/il` call it).
New, in `src/il`: `digest,`, `seed-pin`, `seed-pinned?` (seed-pins.fs); `seed-open-copy` (seed-read.fs; the index's maker had it written out); `load-text`, `load-sum`, `load-records`, the two halves of `load-seed` and the hash between them (load.fs); `load-looked` (run.fs), which hands that hash to the caller's word before a record is read; `.strange-seed` (index-make.fs).
New, in `src/cli`: `seed-compared`, `seed-not-final`, `seeds-strange?`, `vouched?`, `.seeds-said` (elab.fs), `?seeds-compared`, `j-apart#` (elab.fs), `seeds-heard` (elab-all.fs), `seeds-yes?`, `strange-word` (warm.fs) and the option.
State: one field in the command's record, `el-seeds-are`. No module-level state.

## The exit status: 6 at best with other seeds
The owner had been told of this when he said yes to the merge of batch six (2026-12-30).
With **other** seeds the best status is 6, as with `--trust-imports`; with **own** seeds it is that of the same run with the right seeds. It is the branch's last commit, so that it can be left out alone. *Why:* a script sees the status first, and other seeds are the case in which nobody knows that something is wrong. Who writes `--own-seeds` knows, and needs `-o FILE.olean`, which writes only with status 0 or 7. *The stricter choice*, equally consistent: 6 for own seeds too, as the user of `--trust-imports` has asked for it as well and still gets 6.

What follows from it: `-o FILE.olean` writes nothing with other seeds and says why, a `.lf` file is written; `warm` answers `accepted-other-seeds` with code 6; a file of a list is not checked a second time for this status (`at-best?`, elab-all.fs).

## Considered and not taken
- *Refuse other seeds in every run*: whoever works on a new Lean version or on the dumper needs runs with them.
- *The hashes in a file beside the seeds*: who can change the one can change the other.
- *Only the index's hash, and seeds only through it*: a run without the index has to know the seeds as well. (Until 2026-12-31 `--final` did not use the index, on purpose; it does now, with all three seeds hashed and compared as before: [ADR 0036](0036-seed-index.md), amendment.)
- *Hash the file and then read it*: the file can change in between.
