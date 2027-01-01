#!/usr/bin/env bash
# Pre-tier check (2026-11-19).
# Every cheap whole-repository check in one keep-going pass, so that a 25-minute tier is
# never the first place a bookkeeping failure shows. Run in a checkout or worktree:
#   GFORTH=/abs/gforth [LEAN=/abs/lean] [LF_GFORTH073=/abs/gforth-0.7.3] [BASE=main] [JOBS=4] scripts/pre-tier.sh
# Exit 0 only if every check passed; prints one line per check, then runs the unit tests the branch
# reaches since BASE on every Gforth (make test-hosts; minutes when a change reaches many). With --cheap it
# ends before those: make pre-tier-cheap, the first job of scripts/test-run.py.
set -u
prlimit --core=1:1 --pid $$ 2>/dev/null   # no crash dump of a test (scripts/core_limit.py)
. "$(dirname "$0")/start-limit.sh"
lf_local_gforth "$PWD/.tools" gforth || true
G=${GFORTH:-$lf_gforth}
L=${LEAN:-$PWD/.tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lean}
B=${BASE:-main}
fail=0
run() { local name=$1; shift; local out; out=$("$@" 2>&1 </dev/null); local rc=$?
  if [ $rc -eq 0 ]; then echo "ok    $name"; grep '^NOT COMPARED' <<<"$out" | sed 's/^/        /'; else echo "FAIL  $name (exit $rc)"; echo "$out" | tail -30 | sed 's/^/        /'; fail=1; fi; }
run "git tree clean"            bash -c 'test -z "$(git status --porcelain)"'
run "test classes"              python3 scripts/test-classes.py
run "duplicates"                python3 scripts/check-duplicates.py
run "new small copies"          python3 scripts/check-duplicates.py --new-words --base "$B"
run "forth quality + review log" python3 scripts/check-forth-quality.py --base "$B"
run "verdict version"           python3 scripts/check-verdict-version.py --base "$B"
run "library callers"           python3 scripts/check-lib-callers.py
run "file words"                python3 scripts/check-file-words.py
run "outcome steps"             python3 scripts/check-outcome-steps.py
run "progress"                  python3 scripts/check-progress.py
run "agent sync"                python3 scripts/check-agent-sync.py
run "planted faults table"      python3 scripts/mutants.py --check   # also: no fault test names .tools/
run "changed faults load"       python3 scripts/mutants.py --load --base "$B" --gforth "$G" --jobs "${JOBS:-4}"
run "layers"                    python3 scripts/check-layers.py --gforth "$G"
# Gforth 0.7.3 loads every source without a word (2026-12-28: a warning there reached main, as no check before a push saw it).
G73=${LF_GFORTH073:-$(git rev-parse --path-format=absolute --git-common-dir)/../.claude/work/A/gforth073.sh}
if [ -x "$G73" ]; then
  run "sources, layers, 0.7.3"  make -s -j2 smoke check-layers GFORTH="$G73"
else echo "SKIPPED, NOT RUN: sources and layers on Gforth 0.7.3 (no $G73; LF_GFORTH073 names it)"; fi
run "tactic registry"           env GFORTH="$G" python3 tests/front/check_registry.py
run "error catalogue"           env GFORTH="$G" python3 -c 'import importlib.util as u; s = u.spec_from_file_location("ca", "tests/author/check_author.py"); m = u.module_from_spec(s); s.loader.exec_module(m); m.check_catalogue()'
run "docs links"                make -s check-docs GFORTH="$G"
run "doc examples"              make -s check-doc-examples GFORTH="$G"
run "portable Forth"            make -s check-portable-forth GFORTH="$G"
run "Lean sources cited"        make -s check-lean-sources GFORTH="$G" LEAN="$L"
run "export list"               env GFORTH="$G" python3 tests/core/test_ndjson_emit.py
run "standalone libraries"      env GFORTH="$G" python3 tests/lib/test_standalone.py
run "library requires"          python3 tests/lib/test_requires.py
run "derivation log isolation"  python3 tests/core/check_log_isolation.py
# The other checks of the sources that make test has, Python or shell, under 2 s each (2026-12-21:
# a full run must not be where one of them is first seen).
run ".tools not tracked"        make -s check-tools-untracked
run "documented facts"          python3 tests/docs/test_doc_facts.py
# The host tests below are Forth files only; this one holds the help against the words that read the options (2027-01-01: first seen red in batch 9's full run).
run "options and help"          env GFORTH="$G" python3 tests/cli/test_leanforth.py Behaviour.test_elab_listed
run "demos page"                python3 tests/demos/build_page.py --check
run "emitter's compiled words"  python3 tests/il/emit-words.py
run "front imports"             python3 tests/front/test_front_imports.py
run "omega tables"              python3 tests/front/omega/test_tables.py
for t in test_eqn_data test_merged_binders test_refl_data test_name_data; do
  run "data fixtures: $t"       python3 "tests/front/$t.py"
done
run "program IR blocks"         python3 tests/program/check_program_ir.py
run "verification conditions"   python3 tests/program/vc_check.py
run "program receipts"          python3 tests/program/receipt_check.py
run "log catalogue"             env GFORTH="$G" python3 tests/core/check_log_catalogue.py
run "diagnostics catalogue"     env GFORTH="$G" python3 tests/core/check_diagnostics_catalogue.py
run "no unguarded Lean fallback" bash -c '! grep -rn -E "\\$\\{LEAN:-lean\\}|os\\.environ\\.get\\(\"LEAN\", *\"lean\"\\)" tests scripts'
run "Python: undefined names"   python3 - <<'PY'
import ast, builtins, subprocess, sys
bad = 0
for f in subprocess.run(["git", "ls-files", "tests/*.py", "scripts/*.py"], capture_output=True, text=True).stdout.split():
    try:
        t = ast.parse(open(f).read())
    except SyntaxError as e:
        print("syntax", f, e); bad = 1; continue
    st = {n.id for n in ast.walk(t) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    st |= {a.arg for a in ast.walk(t) if isinstance(a, ast.arg)}
    st |= {n.name for n in ast.walk(t) if isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef))}
    for n in ast.walk(t):
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            st |= {(a.asname or a.name).split(".")[0] for a in n.names}
        if isinstance(n, ast.ExceptHandler) and n.name: st.add(n.name)
        if isinstance(n, (ast.Global, ast.Nonlocal)): st |= set(n.names)
    und = {n.id for n in ast.walk(t) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
           and n.id not in st and not hasattr(builtins, n.id) and n.id != "__file__"}
    # a function that both rebinds and calls a module-level function of the same name
    tops = {n.name for n in t.body if isinstance(n, ast.FunctionDef)}
    for fn in ast.walk(t):
        if isinstance(fn, ast.FunctionDef):
            stores = {n.id for n in ast.walk(fn) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
            calls = {n.func.id for n in ast.walk(fn) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)}
            for name in (stores & calls & tops) - {fn.name}:
                print("shadowed", f, fn.name, name); bad = 1
    names = [n.name for n in t.body if isinstance(n, ast.FunctionDef)]
    for name in {x for x in names if names.count(x) > 1}:
        print("defined twice", f, name); bad = 1
    if und: print("undefined", f, sorted(und)); bad = 1
sys.exit(bad)
PY
if [ "${1:-}" = --cheap ]; then
  echo; [ $fail -eq 0 ] && echo "pre-tier: the cheap checks passed" || echo "pre-tier: FAILED"
  exit $fail
fi
# Last, so that the cheap checks have been read by then, and not through run(), which holds the
# output back: the unit tests of the files the branch reaches, on gforth, gforth-fast and Gforth
# 0.7.3 (whose whole run is make daily's alone; a word it lacks broke main on 2026-12-19).
if python3 scripts/test-hosts.py --base "$B" --jobs "${JOBS:-4}" --gforth "$G" --lean "$L" </dev/null; then
  echo "ok    unit tests on every Gforth"
else echo "FAIL  unit tests on every Gforth (make test-hosts)"; fail=1; fi
echo; [ $fail -eq 0 ] && echo "pre-tier: all checks passed" || echo "pre-tier: FAILED"
exit $fail
