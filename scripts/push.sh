#!/bin/bash
# The only way to push to main (owner, 2026-11-12): runs everything the rules require on HEAD, records the results in
# .claude/work/ci/<hash>-result.txt, and pushes only when all pass.
#   1. the progress check (scripts/check-progress.py: stage words, progress report, Now/next/later)
#   2. the Forth review log and style ratchet, strict (scripts/check-forth-quality.py --strict), and whether each
#      commit that changes the checker says what it does to saved results (scripts/check-verdict-version.py)
#   3. the suites of the change tier of origin/main..HEAD (owner, 2026-11-13, plan 9.4.6; scripts/test-tier.py), run
#      by scripts/test-run.py: each target that has no recorded pass on the same inputs (owner, 2026-11-17), one by one,
#      in worktrees of their own and under a memory limit. What the branch's full run passed is not run again, and
#      what passes here is recorded at once, so after a failure the next push runs only what is missing. Every tier whose range adds or modifies a Forth file of
#      src/ first runs the branch coverage check (make cover-changed, owner 2026-11-19: the changed files' unit
#      tests under coverage, failing on a never-run block of a changed line); the full tier (tests/ratchets/test-classes.ratchet)
#      then runs make test on Gforth 1.0, make test-unit on gforth-fast and make check-rest (every pinned-Lean
#      comparison). A push runs only its own tier: a documentation push the documentation and progress checks, a
#      code push its tier once, with the Lean cache. Gforth 0.7.3 and the whole-suite coverage ratchet of every
#      file (make coverage-check) run only in make daily (owner, 2026-11-17 and 2026-11-19).
#   4. the age of the last daily full run (make daily: LEAN_CACHE=0, Gforth 0.7.3 and make coverage-check, run
#      once a night and before a tag): reported, with a warning when none is recorded or it is older than 36
#      hours; a push never runs it and never refuses for it. A tag needs one for its exact tree (make tag-check).
# Usage: scripts/push.sh [--no-cache] [--full] [--dry-run]
#   --no-cache  LEAN_CACHE=0 for the suites; --full  the full tier whatever changed;
#   --dry-run   print the tier, each target that would run with its time, and the daily run's age, then stop: runs,
#               records and pushes nothing (also on a branch other than main, against origin/main).
# The logs, times and peaks of what ran are in .claude/work/ci/<hash>-run/ (run.log, results.tsv, logs/; slowest
# shown; a file STOP there ends the run after what is going). The result line, with every target run here, the records
# reused (commit and date) and the suites the tier did not need, the Gforth and Lean versions, is appended to the
# tracked docs/development/ci-results.log in a follow-up commit.
# JOBS, how many targets run at a time (owner, 2026-11-17): JOBS=N in the environment wins; else 2 when .claude/work/CPU_MODE says "day"; else 5
# when at most two heavy processes (Gforth, Lean, leanexport) of other runs are going, 2 when more
# (LF_HEAVY_COUNT=N stands for the count, for tests). Always under ulimit -u 1200. Never force-pushes.
set -u
cd "$(dirname "$0")/.." || exit 1
ulimit -u 1200
CACHE=1; FULL=""; DRY=""
for a in "$@"; do
  case $a in
    --no-cache) CACHE=0 ;;
    --full) FULL=--full ;;
    --dry-run) DRY=--dry-run ;;
    *) echo "usage: scripts/push.sh [--no-cache] [--full] [--dry-run]"; exit 2 ;;
  esac
done
HEAD=$(git rev-parse HEAD); H=$(git rev-parse --short HEAD); D=.claude/work/ci; mkdir -p "$D"
# One push run at a time: a second run would test a tree the first is still testing.
if [ -z "$DRY" ]; then exec 9>"$D/push.lock"; flock -n 9 || { echo "push.sh: another push run is in progress"; exit 1; }; fi
[ "$(git rev-parse --abbrev-ref HEAD)" = main ] || [ -n "$DRY" ] || { echo "push.sh: not on main"; exit 1; }
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "push.sh: uncommitted changes"; exit 1; }
[ -n "$(git rev-list origin/main..HEAD)" ] || { echo "push.sh: nothing to push (HEAD is in origin/main)"; exit 0; }
heavy=${LF_HEAVY_COUNT:-$(ps -eo comm= | grep -cE '^(gforth[-a-z0-9.]*|lean|leanexport)$')}
DAY=2
if [ -n "${JOBS:-}" ]; then DAY=$JOBS; why="JOBS from the environment"
elif [ "$(cat .claude/work/CPU_MODE 2>/dev/null)" = day ]; then JOBS=2; why="CPU mode day"
elif [ "$heavy" -le 2 ]; then JOBS=5; why="$heavy heavy processes running"
else JOBS=2; why="$heavy heavy processes running"; fi
echo "push.sh: JOBS=$JOBS ($why)"
# --no-gates: the whole-repository checks of scripts/pre-tier.sh are the branch's; the coverage check is in the plan.
TIER=(--base origin/main --name push-slot --slots "$JOBS" --day-slots "$DAY" --lean-cache "$CACHE" --no-gates --nice 10)
[ -n "$FULL" ] && TIER+=("$FULL")
DAILY=(python3 scripts/tested-tree.py daily-status --warn-hours 36)
if [ -n "$DRY" ]; then python3 scripts/test-run.py run "$D/dry-run" "${TIER[@]}" --list; s=$?; "${DAILY[@]}"; exit $s; fi
# Gforth 0.7.3 spins forever after an error; a forgotten probe slows every test run (2026-11-12: 3 h at 100%).
ps -eo pid,etimes,args | awk '$2 > 3600 && $3 ~ /gforth/ {print "push.sh: warning: gforth running " int($2/60) " min: pid " $1}'
RUN=$D/$H-run; mkdir -p "$RUN"; : > "$RUN/tier.txt"   # (that of an earlier try must not tell of this one)
python3 scripts/check-progress.py origin/main; p=$?
python3 scripts/check-forth-quality.py --strict --base origin/main; q=$?
python3 scripts/check-verdict-version.py --base origin/main; v=$?
python3 scripts/test-run.py run "$RUN" "${TIER[@]}"; s=$?
ran=$(awk -F'\t' '{printf "%s%s %s %s s", (NR > 1 ? ", " : ""), $1, $2, $3}' "$RUN/results.tsv" 2>/dev/null)
daily_out=$("${DAILY[@]}"); echo "$daily_out"; daily=$(head -1 <<<"$daily_out")
line="progress $p; forth-quality $q; verdict-version $v; suites exit $s: ran here: ${ran:-nothing}; $(cat "$RUN/tier.txt"); $daily"
echo "$line" | tee "$D/$H-result.txt"
sort -t "$(printf '\t')" -k3,3nr "$RUN/results.tsv" 2>/dev/null | head -8
# The tests ran in worktrees at HEAD: nothing that came to this checkout since then may go with it.
[ "$(git rev-parse HEAD)" = "$HEAD" ] && [ -z "$(git status --porcelain --untracked-files=no)" ] ||
  { echo "push.sh: HEAD or the files changed while the tests ran: not pushed"; exit 1; }
[ $p = 0 ] && [ $q = 0 ] && [ $v = 0 ] && [ $s = 0 ] || { echo "push.sh: not pushed"; exit 1; }
# A tracked record of what was run (owner's rule: record commands, versions and CI status).
. scripts/start-limit.sh; lf_local_gforth .tools gforth || true
gv=$("$lf_gforth" --version 2>&1 | head -1); lv=$(.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version 2>&1 | head -1)
echo "$(date '+%Y-%m-%d %H:%M') $H $line; $gv; $lv" >> docs/development/ci-results.log
# This file alone goes into the commit, whatever is staged, and this commit alone to origin: on top of HEAD, by its number.
git add docs/development/ci-results.log && git commit -q -m "Record the local CI of $H" -- docs/development/ci-results.log || exit 1
NEW=$(git rev-parse HEAD)
[ "$(git rev-parse "$NEW^@")" = "$HEAD" ] || { echo "push.sh: a commit came to main at the last moment: not pushed"; exit 1; }
git push origin "$NEW:refs/heads/main"
