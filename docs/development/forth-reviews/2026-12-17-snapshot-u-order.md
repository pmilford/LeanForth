# Forth review: the snapshot writer uses the library's `u-order` (2026-12-17)

Range: `1c9b8bc4..73bbb8b7` (branch fix-u-order; `src/kernel/env-snapshot.fs`, one line removed,
one `require` added). Reviewer: the independent Forth reviewer (Opus), read-only.

Why the change: converter slice 1a added `u-order` to `lib/bits.fs`. The snapshot writer kept a
private word of the same name, which the whole-suite coverage ratchet of `make daily`
(2026-12-17) then counted as a never-run block (39 against 38 allowed).

Verdict: **may merge**. Findings: 0 blocking, 0 high, 0 medium, 1 low.

What the reviewer checked:

1. Same values: the old and the new word agree on 800,256 pairs (a 16 by 16 grid of edge values
   and random equal, adjacent and unrelated pairs), 0 mismatches, on Gforth 1.0, gforth-fast and
   Gforth 0.7.3.
2. No shadowing: `bits.fs:85` holds the only `u-order` in `src/`; after loading
   `env-snapshot.fs` the search order finds the library's word on both engines.
3. Snapshot bytes cannot change: same value, same stack effect, no side effect, so
   `part-order` and the sort it drives give the same order.
4. Load order: `bits.fs` was already loaded indirectly; the new `require` states the dependency.

Low, fixed in the commit that adds this record: `docs/development/FORTH_LIBRARY.md` named only
the parser as a caller of `u-order`; it now names the snapshot writer and `bignum.fs` too.

Checks run by the orchestrator: `make test-environment` exit 0 with 9 of 9 planted faults caught;
the whole-suite coverage check and the kernel tier are run before the push.
