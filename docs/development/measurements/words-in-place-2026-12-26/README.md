# Calls of each word in a check, and the words compiled in place (2026-12-26)

The measurement behind [KERNEL_SPEED.md, section 13](../../KERNEL_SPEED.md). Source: b4dffc342, before the change; Gforth 1.0.0 `gforth-fast`, one job. No timing is
involved in the choice, so the load of the machine does not matter.

- `tools/calls.sh TREE DIR EXPORT` checks an export with every basic block of the source counted (Gforth's `coverage.fs`, by `scripts/coverage-gforth.sh`). The first block
  of a definition is counted once a call. The two exports: 7,498 declarations of Mathlib (`pp1.ndjson`, 29 MB) and all of `Init` (59,349 declarations, 346 MB). A counted
  check takes about twice the time.
- `tools/hot-words.py TREE DIR...` ranks the short words that may be compiled in place and prints the 110 with the largest share of all calls in one run.
- `words.txt` is its output: the share in per cent of all calls in each run, the size of the body (words in place counted by their own bodies), file and word; then the words as hot as
  these that stay calls, and why.

```sh
GFORTH=.../gforth-fast calls.sh TREE counts/pp1 pp1.ndjson
GFORTH=.../gforth-fast calls.sh TREE counts/init init.ndjson
hot-words.py TREE counts/pp1 counts/init > words.txt
```

The tools read a tree in which the words are not yet in place; in one where they are, calls are counted all the same (while coverage is counted, `macro:` compiles calls).
