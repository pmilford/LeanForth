# LeanForth — Claude Code notes

The project rules live in `AGENTS.md`, shared with Codex. This file adds Claude Code specifics only.

@../AGENTS.md

## Toolchain

- Gforth 1.0.2: `.tools/gforth-1.0.2/bin/gforth`; Lean 4.35.0: `.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`;
  the Makefile finds both. Reinstall with `scripts/install-gforth.sh` and `scripts/install-lean.sh`.
- **Never run the elan proxies (`.tools/elan/bin/{elan,lean,lake}`) without `ELAN_HOME` at `.tools/elan`**: elan would
  download 3 GB into `~/.elan`. Use the binary above.
- Lean's C++ source for the pinned version is in `.tools/lean-src/v4.35.0/`: read it for rules Lean implements in C++
  instead of inferring them.
- `.tools/` is ignored by git, machine-local and the user's data. Never delete it, never link or create one in a worktree.

## Checks

- Inner loop: the test file itself or `make test-changed`; then `scripts/pre-tier.sh`, `make cover-changed`, and once at
  the end `make tier JOBS=2..4` (`DRY_RUN=1` lists it). Do not start several make commands at once.
- A new test target needs a row in `tests/ratchets/test-classes.ratchet`.
- Reviewers probe and plant their own faults; they do not repeat recorded suite runs.
- `make daily` alone runs the whole-suite coverage check, Gforth 0.7.3 and the runs without the Lean cache;
  `make tag-check` must pass before a tag.
- Timings and tables: `docs/development/TESTING_STRATEGY.md`, "Running the suites" (search it, it is long).

## Reviews

- Agents: `.claude/agents/{architect,forth-reviewer,done-checker}.md`, kept in step with `.codex/agents/`.
- An AI review alone never satisfies the review gates of `AGENTS.md`.

## Git

- Commit subjects: a short imperative sentence without a prefix ("Diagnose mixed definition type and value pairs").
- The `pre-claude` tag (`1db530d`, 2026-11-02) ends the part written with OpenAI Codex.
