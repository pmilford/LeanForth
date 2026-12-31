# Trust review of tr-walk (f285eb754 against tr-batch-4, a8e2a9de1), 29 December 2026

**Verdict: GO WITH CHANGES.** Nothing false was accepted, nothing was lost, no refusal had the status 0. High 0, medium 1, low 3.
The medium finding is a hole in the tests; the code there is right. F2 to F4 are words and one odd case that was there before.

Reviewer: an AI agent that wrote none of the change. Host: gforth-fast 1.0.2, x86-64; all in a private clone, now deleted. No suite was run.

## Findings

### F1 (medium): no test asks the object map beyond the first 4 KB of a part, or at the offset "size"
`src/rt/region.fs:136` (`map-byte`), `:141` (`inside?`); tests `tests/rt/region.fs`, `tests/rt/region-both-ways.fs`.
Both forms use the same `map-byte`, `mark` and `inside?`, so the comparison of the two forms cannot see a fault in them. The test
"every even address of a part" in region.fs uses a part of about 420 bytes. Two faults I planted passed both files:

| Planted | Effect | region.fs | region-both-ways.fs |
| --- | --- | --- | --- |
| `6 rshift` -> `6 rshift 62 min` in `map-byte` | above 4 KB the marks fall together: a pointer into the middle of an object is taken | passes | passes |
| `size @ u<` -> `size @ 1+ u<` in `inside?` | a pointer just past the end is asked; for a size that is a multiple of 512 that reads the byte behind the map | passes | passes |

Repair: this test, for tests/rt/region.fs, and the two faults for tr-walk.toml. I ran it: it passes on f285eb754 and fails with each fault.

```forth
\ The object map asked without the walk: each cell of a part of size bytes marked alone, then
\ every offset around the part asked. Wrong answers are counted.
create one-view /view allot   variable wrong
: ?right ( flag -- ) 0= if 1 wrong +! then ;
: object-there? ( off -- flag ) one-view view-base @ + one-view view-object 0<> ;
: one-marked ( size off -- ) {: size off :}
  one-view view-begin @ off + one-view mark
  size 9 + -9 do i object-there?  i off = = ?right loop
  one-view view-bits @ size map-bytes erase ;
: size-asked ( size -- ) {: size :}
  size region-memory  one-view /view erase
  dup size $7f0000000000 one-view view!
  one-view size inside? nip nip 0= ?right
  size 0 ?do size i one-marked cell +loop  free throw ;
T{ 1 size-asked 64 size-asked 65 size-asked 512 size-asked 513 size-asked 4680 size-asked wrong @ -> 0 }T
```

### F2 (low, there before the branch): a file with an odd base address can be taken, and then the two forms leave different memory
`src/rt/region.fs:278-279` says "the root of such a file is refused, root-it"; `docs/development/MODULE_FILES.md:164` ff. says the two
forms do the same. Both are untrue for a server or private part whose root points into an earlier part: that root is even and is found there.
Made: base 0x7e0000000001, root = the main part's root, object 0 a constructor with the scalar 1, object 1 a constructor with the
field base+96 (odd, so a scalar). `compacted-region-read` takes it. `region-walk` leaves the field 0x7E0000000061; `read-walk` (which
asks for an own object before it asks for a scalar) leaves a memory address. In 12,000 files moved to another base with all their own
pointers, 1,192 differed so, every one with an odd base; 12,000 with even bases: none. tr-batch-4 does the same, for constructors;
now arrays too.
Why it is harmless: the root lies in the other part, whose objects cannot point to this one, and a later part's pointer to an object here
would be odd, which every form takes as a scalar. So nothing reaches the changed fields.
Repair (one line, both forms then agree always): refuse an odd base, or better one that is not at a cell, in `views-it` or `walk-set`
(refusal 1 would serve), with this file as its test. Lean writes only multiples of 65536. That refuses files that are taken today
although Lean never makes them, so it touches what is read: if you do not want that in this branch, correct the comment and the
document ("can be taken when its root is in another part; nothing then reaches its objects") and make the refusal a plan row.

### F3 (low): the document names users of `region-walk` that do not exist
`docs/development/MODULE_FILES.md:143-145` ("`olean` and the writer use the same walk with other actions"). In `src/` the only place with
`region-walk` is its definition, `src/rt/region.fs:233`; region-write.fs uses `region-head` and `region-fields`. So the definition as a
whole loop is run by tests alone; a user's run reaches it only through `object-step`. Repair: say that.

### F4 (low, not of this change): a Nat with a negative big number is read as its absolute value
`src/bridge/expr.fs:167` (`nat-shaped?`) accepts any big number. A module file whose literal 123456789012345678901234567890 had
its GMP size negated was taken, and all of LeanForth (printing, elaborator, kernel) read the positive number: `dmgNum = 1234...890` and
`dmgNum - 1 = ...889` accepted, `Nat.ble dmgNum 5 = true` refused. Consistent, and nothing false; pinned Lean reads such a file otherwise (it
printed 14083847773837265618), as it has no meaning there. Repair, elsewhere: a plan row to ask for sign > 0 in `nat-shaped?`.

## The questions

**Damaged files, fast form against the definition.** My own fuzzer, not the branch's: alterations at real object starts (count, size, field
count, kind, first three cells with 29 limits near 0, 2^31, 2^48, 2^60 to 2^64, pointers to other objects, 8 bytes about them, about a part's
end and into other parts, self pointers, base, root, cut). Compared: THROW code, the object it stopped at, all memory, the object map, the root.
All on the fixture's three parts, after the check of the header (which the
branch does not change).

| Files | Number | Taken | Unlike |
| --- | ---: | ---: | --- |
| 1 to 3 random alterations | 300,000 | 65,147 | 0 |
| every byte (from byte 48) with each of 256 values | 2,994,176 | 1,089,878 | 0 |
| cut at every length | 11,579 | 3 | 0 |
| every cell with each of 29 limits | 41,876 | 16,691 | 0 |
| 15 objects, all 65,536 values of the size, then of field count and kind | 2 x 1,966,080 | 208,210 and 144,649 | 0 |
| moved to another base, own pointers with it | 12,000 | 5,423 | 1,192, all with an odd base (F2) |

- The 3 cuts taken are the whole files. No THROW code but region.fs's own ever came out.
- The first four forms (fast and definition, as Forth and as machine code) and **tr-batch-4's definition** gave the same 300,000 answers. For the
  other rows the new definition and the fast form were compared in Forth and in machine code (same digests), and tr-batch-4's gave the same answers
  but for F2's files. So the definition did not move with the change of the map.
- Real files: all 7,632 module files of Lean's library (1.75 GB), each with its parts, by both forms as machine code: the same memory, maps and
  roots, none refused. The comparison does see faults: a lost last field of constructors with five fields made 7,184 files unlike.
- A string whose character count disagrees is taken by both, as before (Lean trusts it too, documented). With "hello" said to have 3
  characters the four theorems were accepted and are true.
- A file that changes while it is read: by reading only. It is read once into memory; size, header, checksum and walk use that copy; one that gave fewer bytes than its size is refused.

**Table of masks.** Each of the 64 entries right; for 328 file sizes from 1 to 1,093 bytes, each cell marked alone and every offset from 80 before to 80
after the part asked: 10.4 million answers, none wrong, as Forth and as machine code. The last byte of the map is inside its memory for each. `mark`
sets the same bits as the former words by cells.

**The generator.** By reading: a label's kept `w-memory` is set once, by the first to reach it, and each later one moves r13 until its own
`w-memory` is the same, so [r13 + 8*w-memory] is the same item whichever way it came, also with another depth; a label reached
only by jumps gets the kept value back; calls and returns still bring r13 to its fixed place, so CATCH, THROW and the engine never see the kept one.
`lea` leaves the flags. No primitive reads r13 past this (`sp@` keeps its word threaded).
By running: 60,000 random words, each with eight inputs, as Forth and as machine code, 0 different, all translated: IF branches that end at
different depths, loops that grow or shrink the stack, two WHILEs, CASE with ?OF and EXIT in a branch, EXIT within loops (UNLOOP), LEAVE, ?LEAVE,
locals, CATCH of words that THROW from the middle (23,248 results were a THROW). The branch's generator of random words (test_native.py) makes only words
whose depth is balanced at every label, has no EXIT outside its short words, and has no CASE and no CATCH. Its two label faults are caught by it and by mine.
A third of mine (a label's place noted wrongly when it is under -8 cells) only my words caught; a fourth (the place cut to 12 cells at most) neither reached. Worth adding: those forms, as a plan row.

**The start-up step.** Each file's class is found from the same word as before; `tests/cli/machine-code.fs` passes (as machine code, checker translated).
`checkers-last#` is not set to 0 now (it was a variable), but only elab-native.fs reads it, after `checker-loaded`: no fault.

**The options.** All read through `compacted-region-read`. The user's command `leanforth elab` over a small private module:
21 damaged files (three accepted: the whole one, F4's, the character count), the same report from f285eb754, from it with `--no-machine-code`, and from
tr-batch-4. Six of these under none, `--final`, `--final --jobs 2`, `--kept --jobs 2` (after a good run had filled the kept file), `--trust-imports` and
`--no-kept`; eleven sets of a three-part module (pointers into another part's object, its header, its end; cut; server to private; overlapping bases)
under none, `--trust-imports` and `--final --jobs 2`; four more under `--trust-imports` from a file with a `module` header, with and without
machine code (6 for the good one, as documented). Every damaged one: exit 1 with the reader's or Lean's text, never accepted, no option different.
A big number whose only limb is made small (5) is 5 to the kernel too: `= 5` accepted, `≠ 5` refused.

**Do the tests see what matters?** 21 faults of mine in region.fs, through region.fs and region-both-ways.fs: 18 caught by one or both. Missed: F1's two, and
a limit of 2^60 for 2^48 in `not-plain`, which changes nothing (2^60 cells are still more than any file). Faults in the definition alone (top limb, a thunk's code,
2^61 elements, own overlap, odd root) are seen only by region.fs, as both forms share those words: that file must stay beside the other.

## Not looked at
- `make tier`, `make test-native-fast`, tests/cli/words-both-ways.fs and any Mathlib run; the counts of instructions and seconds in the document.
- Other Gforths (1.0.0, plain gforth, 0.7.3) and other processors; the Forth style (REVIEW-walk-forth.md is another's).
- `check --olean`, `convert`, `warm`, `elab --all`, and more than 2 jobs. A module file replaced on disk between two reads of one `--final` run.
- Large files altered one by one (only the fixture's parts, up to 5,192 bytes, and one of 46 KB through the command).
- Damage that keeps the format right but changes a proof, beyond a changed limb and a changed string (both refused): that is the kernel's side, not the walk's.

## Answers (29 December 2026, commits 0f87bee84 and 4ebd61ac4)

| Finding | Answer |
| --- | --- |
| F1 | Done: the reviewer's test in `tests/rt/region.fs`; faults `walk-map-one-page`, `walk-size-inside`. |
| F2 | Refused (refusal 11), any base address that is not a multiple of 8. Looked at first: the 57,979 module files of Lean's library, Mathlib with its packages, and our tests, `.ir` and `.ir.sig` too: each a multiple of 64 KiB. Tests: an odd base, an even one between two cells, the reviewer's file. Faults `walk-odd-base-taken`, `walk-base-odd-only`. |
| F3 | Done: MODULE_FILES.md says what runs the definition. |
| F4 | Done, in a commit of its own: `nat-shaped?` asks for a number above 0, and an mdata value's `Int` has a word of its own. A theorem over the reviewer's kind of file is now "not checked: it uses the imported 'dmgNum', which LeanForth's kernel refused as malformed". Pinned Lean takes the file without a word. |
| The generator's random words | Plan 9.4.9zzzh (3). |

# Second look: f285eb754..67de9f2c2 (30 December 2026)

**Verdict: GO.** F1 to F4 are answered. No damaged file that carries a wrong number or address into a checked statement got status 0; no way to a
negative Nat into the kernel was found. Two new low points, both of wording (S1, S2). Private clone at 67de9f2c2, now deleted; no suite was run.

## What is left (both low)

**S1. In mdata a negative Nat is not refused, only never kept or used.** The kernel bridge drops an mdata node and takes the expression in it
(`src/bridge/export.fs`, `mdata#`); `field-sound?` in `src/bridge/module-parts.fs:410` is asked only when two modules hold one theorem. So a module file whose
theorem has `mdata (k := ofNat -N)` in its type is accepted, exit 0, by `elab` in all four forms and by `check --olean`; the same for a name with such
a number inside mdata. Nothing false: the checker never sees either. But "also in names, indexes and mdata" is true of mdata for that comparison only, and
MODULE_FILES.md ("where a `Nat` is asked for ... is refused by the bridge") can be read otherwise. Repair: a half sentence there.

**S2. The message names an import that is not there.** When the negative literal stands in the user's own declaration (put there by an elaborator, or by
`⟨_, c⟩` over a theorem whose type has it), the refusal says "it uses the imported '[anonymous]', which LeanForth's kernel refused as malformed". The status (4)
is right. Repair, when convenient: "it holds a malformed term".

## What was tried

**A negative big number at each kind of place.** I made small module files with pinned Lean (`addDecl`, `writeModule`; import Init.Prelude only), each with one big number
of its own, and negated that one in the file. Each was used by a theorem under `elab` alone, `--trust-imports`, `--kept` (after the undamaged file had filled
the kept file) and `--final`, and read by `check --olean`.

| Where the number is | Undamaged | Negated: elab, all four forms | Negated: check --olean |
| --- | --- | --- | --- |
| literal in a definition's value | 0 | 4, malformed | 4 |
| literal in a theorem's type; in its proof (a `let`) | 0 | 4, malformed | 4 |
| a constant's name; a level parameter's name; a binder's name | 2, "cannot check yet" (a number in a name above the limit) | 4, malformed | 4 |
| mdata: a Nat; a Name with a number | 0 | 0 (S1) | 0 |
| mdata: an Int, negative as Lean wrote it | **0, still read** | 0 (turned positive) | 0 |
| private part of a `module` file (value of a private definition that the proof of the theorem uses) | 0 | 4 from a plain file, also with `--trust-imports` | not run |
| the same, used from a file with a `module` header | 0 | 4; with `--trust-imports` 6, "accepted on trust ... 1 of them believed, not checked" | not run |

- The last row is as `--trust-imports` is documented: what the imports hide is believed, never 0.
- **Reached by the elaborator's code only.** An elaborator that takes the raw literal out of the imported definition's value and puts it into the new declaration: refused, 4, in
  all four forms, and so for a `def`, an `example`, and with `debug.skipKernelTC`. One that computes with it (`n + 1`) gives a positive number, the same one in the
  printed statement and in the kernel. One that uses the compiled constant gets the positive number too. So what is shown is what was checked.
- By reading: every expression on its way to the kernel passes `expr#`, which asks `expr-shaped?` (bound-variable index, literal, projection index, names) first, for believed
  imports too; the counts of a constant (parameters, fields) must be small numbers. Not run: a negative index of a bound variable or of a projection.

**A base address between two cells.** A file with all its pointers moved with the base by 1, 4 and 7: `elab` 1, "a base address that is not at a cell", by 1 also with `--trust-imports`,
`--final`, `--kept`; by 8: read and accepted. The private part alone moved by 1: 1, also with `--trust-imports`. `check --olean`: by 1 and 4: 4, the same text; by 8: 0.

**Real files.** My own scan (Python, read only; a big number is known by its header and by GMP's pointer to its own limbs):

| Folder | Module files | Big numbers | Negative | Zero |
| --- | ---: | ---: | ---: | ---: |
| Lean's library | 12,718 | 390 | 0 | 0 |
| Mathlib | 43,215 | 1,873 | 0 | 0 |
| its packages (batteries, aesop, Qq, importGraph, plausible, proofwidgets, LeanSearchClient) | 2,030 | 152 | 0 | 0 |
| physlib | 5,610 | 716 | 0 | 0 |

`.olean`, `.olean.server`, `.olean.private`, `.ir` and `.ir.sig`, 9.0 GB. Not one is negative, for a Nat or an Int, so the new refusal meets no real file of these. None holds a number that should have been a
small one. The 2,415 of the first three rows are the number that MODULE_FILES.md gives. The scan does find a negative one in my damaged files. (No built files: the package Cli, `.tools/rh`.)

**The rest of the change.** `tests/rt/region.fs` and `tests/rt/region-both-ways.fs` pass (as Forth). The renamed limit 2^48 is the same condition. My large comparison of altered
files was not repeated: the walk's own steps did not change.

## Answers to the second look (29 December 2026)

| Finding | Answer |
| --- | --- |
| S1 | Done: MODULE_FILES.md says that such a number inside `mdata` is not refused, and why. BEYOND_LEAN.md has a row of its own for the negative number (BI-36). |
| S2 | Done: with no import to blame the message is "it holds a term of its own, which LeanForth's kernel refused as malformed" (`uses-import`, `how+` in `src/bridge/add-decl.fs`; test in `tests/bridge/recheck-cases.fs`; faults `own-term-called-an-import`, `own-term-with-a-quote`). |
