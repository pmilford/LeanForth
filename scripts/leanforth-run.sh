# Sourced by bin/leanforth and bin/leanforth-checker (bash), after they set
# root (the checkout), lf_entry (the Forth file that loads the command line:
# src/main.fs, or src/load/cli-checker.fs) and the EXIT trap, and read
# scripts/start-limit.sh, and set GFORTH_ENV=off: verify, the engine chosen,
# the arguments that name one file, the commit, the run of the command line,
# and its exit status. It was bin/leanforth's own until 2026-11-19 (branch
# layered-loads); the two launchers differ only in what they load.

# verify (plan 8.4.1c): checking a Forth word against its contract runs the driver
# scripts/program_verify.py, which needs Python 3 and the pinned Lean 4.35.0 (the owner
# allowed both for V1 only, 2026-11-13) and starts this command's check itself. Its exit
# status is the CLI's, 0 to 6; any other (Python missing, a crash of the interpreter) is
# an internal fault, 5, never a verdict.
if [ "${1:-}" = verify ]; then
  shift
  python3 -I "$root/scripts/program_verify.py" "$@" </dev/null
  status=$?
  case $status in
    0 | 1 | 2 | 3 | 4 | 5 | 6) exit "$status" ;;
    *) printf 'error: internal: leanforth verify ended with status %s\n' "$status"; exit 5 ;;
  esac
fi

# The engine of check, replay or print: an argument --fast or --checked.
# Which options take a value is known only to the Forth side
# (src/cli/leanforth.fs, cli-option-table), which also refuses both
# together; a value spelled --checked (--record --checked) only changes the
# engine, never a verdict.
fast=false
checked=false
case ${1:-} in
  check | replay | print)
    for argument in "${@:2}"; do
      case $argument in
        --fast) fast=true ;;
        --checked) checked=true ;;
      esac
    done
    ;;
esac
# Default engine: gforth-fast for every command but with --checked.
engine=gforth-fast
if $checked; then engine=gforth; fi
# The engine named, from this checkout's tools or the PATH.
find_engine() {
  if lf_local_gforth "$root/.tools" "$1"; then
    printf '%s' "$lf_gforth"
  elif command -v "$1" >/dev/null 2>&1; then
    printf '%s' "$1"
  else
    return 1
  fi
}
# LeanForth needs Gforth 1.0.2: the reason why there is none, and how to get it.
no_engine() {
  printf 'leanforth: %s; LeanForth needs Gforth 1.0.2. To install it beside any other:\n  cd %s && scripts/install-gforth.sh .tools/gforth-1.0.2\n' \
    "$1" "$root" >&2
  exit 5
}
# Whether a checkout from before 2026-12-29 still has Gforth 1.0.0 in .tools/gforth.
old_told='the Gforth in .tools/gforth is 1.0.0, which is no longer supported'
old_one() {
  case $("$root/.tools/gforth/bin/gforth" --version 2>&1 </dev/null) in 'gforth 1.0.0'*) ;; *) return 1 ;; esac
}
no_fast() {
  printf 'leanforth: note: no %s found; checking with %s\n' "$1" "$2" >&2
}
# The fast engine beside GFORTH: the gforth-fast in its folder (for the
# Makefile's scripts/gforth-strict.sh, scripts/gforth-fast), or on PATH
# for a GFORTH without a folder; GFORTH itself when it is a gforth-fast.
beside_fast() {
  case ${GFORTH##*/} in
    gforth-fast*) printf '%s' "$GFORTH" ;;
    *) case $GFORTH in
         */*) printf '%s' "${GFORTH%/*}/gforth-fast" ;;
         *) printf '%s' gforth-fast ;;
       esac ;;
  esac
}
named=false
if [ -n "${GFORTH:-}" ]; then
  named=true
  if $fast; then
    candidate=$(beside_fast)
    if command -v "$candidate" >/dev/null 2>&1; then
      GFORTH=$candidate
    else
      no_fast "$candidate" "$GFORTH"
    fi
  fi
elif GFORTH=$(find_engine "$engine"); then
  :
elif GFORTH=$(find_engine gforth); then
  if [ "$engine" = gforth-fast ]; then no_fast gforth-fast "$GFORTH"; fi
elif old_one; then
  no_engine "$old_told"
else
  no_engine 'no Gforth found'
fi
# Gforth 1.0.0, which LeanForth ran on until 2026-12-31, is refused. Only an engine that GFORTH
# names or the PATH gives is asked for its version: not the pinned one, nor the wrappers of the
# tests. Any other version runs as it can (Gforth 0.7.3: the parts that need no more); but
# whoever still has 1.0.0 in .tools/gforth is told so, and not given what the PATH happens to have.
version=
case $GFORTH in
  "$root"/.tools/gforth-1.0.2/* | "$root"/scripts/* | "$root"/tests/*) ;;
  *)
    version=$("$GFORTH" --version 2>&1 </dev/null)
    case $version in
      'gforth 1.0.0'*) no_engine "$GFORTH is Gforth 1.0.0, which is no longer supported" ;;
      'gforth 1.0.2'*) ;;
      'gforth '*)
        if ! $named && old_one; then no_engine "$old_told"; fi ;;
    esac ;;
esac
LEANFORTH_ENGINE=${GFORTH##*/}
export LEANFORTH_ENGINE

# The arguments that name one existing file (test -ef: the same device and
# inode, through symbolic links and relative names), as " I:J " pairs of
# their indices, the command 0 and I < J, in LEANFORTH_SAME_FILES, and as
# " Im:J " when the manifest an export argument I would have
# (I.manifest.json, read with it) is argument J, and " Ip:J " when
# I.partial (written first by --save-snapshot I, then renamed) is argument
# J. The Forth side, which
# alone knows each option's role, refuses a file written that is one read
# or written by another argument (cli-same-file?), exit 4, before anything
# runs.
same=' '
arguments=("$@")
for ((i = 1; i < ${#arguments[@]}; i++)); do
  manifest="${arguments[i]}.manifest.json" partial="${arguments[i]}.partial"
  for ((j = 1; j < ${#arguments[@]}; j++)); do
    if [ "$j" != "$i" ] && [ -e "$manifest" ] && [ "$manifest" -ef "${arguments[j]}" ]; then
      same+="${i}m:$j "
    fi
    if [ "$j" != "$i" ] && [ -e "$partial" ] && [ "$partial" -ef "${arguments[j]}" ]; then
      same+="${i}p:$j "
    fi
    if [ "$j" -gt "$i" ] && [ -e "${arguments[i]}" ] &&
       [ "${arguments[i]}" -ef "${arguments[j]}" ]; then same+="$i:$j "; fi
  done
done
export LEANFORTH_SAME_FILES=$same

# The checkout's git commit, and whether tracked files differ from it, for
# version and for the run record (check --record, replay); none outside a
# git checkout.
commit= modified=false
case ${1:-} in
  check | replay | version | --version)
    commit=$(git -C "$root" rev-parse HEAD 2>/dev/null) || commit=
    if [ -n "$commit" ] && ! git -C "$root" diff --quiet HEAD 2>/dev/null; then
      modified=true
    fi
    ;;
esac
export LEANFORTH_COMMIT=$commit LEANFORTH_MODIFIED=$modified

# run (the translation route, slice S1; docs/user/RUN.md): a Lean function of a
# seed compiled to Forth words and run, on the engine chosen above, with its own
# entry, src/il/run.fs, after the runtime word set and the kernel bridge
# (src/load/run.fs: part P1's src/rt, part P4's src/bridge), and the sizes the compiled code of
# all of Init, Std and Lean needs (docs/development/SEED.md): a 1 GiB dictionary,
# and data, return and locals stacks for deep recursion (the frames are on the
# locals stack; the bridge's walks recurse natively, as Lean's C++ does, to about
# 2-3 million levels with these, docs/development/BRIDGE.md "Recursion").
# Its status is the CLI's: 0, 2 to 5. Among the leading options, --lean-path DIR (slice
# 5a; docs/user/RUN.md) is the launcher's own: DIR (or DIR:DIR..., or the
# option again, searched in that order) goes first in LEAN_PATH, where Lean's
# importModules, run as Forth words, finds module files (.olean); there is no default
# folder. A --lean-path without DIR, or with build or seeds, is a malformed command line (status 4).
# elab (slice 6a2; docs/user/ELAB.md): a Lean file elaborated by those same compiled words,
# its declarations checked by LeanForth's kernel; run's engine, sizes and --lean-path, its
# own entry, src/load/elab.fs. Status 0 to 6 as check's, and 7 (--compare).
# build MODULE --source S -o DIR (own compile, slice 3b-1; docs/user/BUILD.md): module files made
# from the sources alone, src/cli/build.fs; the options may follow MODULE.
# seeds --from DIR --out SEEDS (own compile, slice 4b-1; docs/user/BUILD.md): the files with Lean's
# code made anew from module files, src/cli/seeds.fs.
# convert FILE.lean -o FILE.lf (slice T1b; docs/user/LF_TEXT.md) is elab, and the file
# written as LeanForth text; with an option of the older convert (docs/user/CONVERT.md),
# whose answers need the syntax data and a library, it is that one, below.
# check FILE.lf (docs/user/COMMAND_LINE.md) is the final run of elab on that text, unless it
# is a text of the older reader: one whose first word is kernel-form, or one given with a
# library or its data (--env, --snapshot, --elab-data), which only that reader takes.
lf_kernel_form() {   # FILE: whether its first line that is no comment begins so
  local line
  while IFS= read -r line || [ -n "$line" ]; do
    line=${line#"${line%%[![:space:]]*}"}
    case $line in '' | "\\"*) ;; kernel-form | kernel-form[[:space:]]*) return 0 ;; *) return 1 ;; esac
  done
  return 1
}
lf_route=
case ${1:-} in
  run | elab) lf_route=$1 ;;
  check)
    for lf_arg in "$@"; do
      case $lf_arg in *.lf) [ -r "$lf_arg" ] && lf_kernel_form "$lf_arg" <"$lf_arg" || lf_route=elab ;; esac
    done
    for lf_arg in "$@"; do
      case $lf_arg in --env | --snapshot | --elab-data) lf_route= ;; esac
    done ;;
  warm | build | seeds) lf_route=elab ;;
  convert)
    lf_route=elab
    for lf_arg in "$@"; do
      case $lf_arg in --syntax | --env | --snapshot | --elab-data | --decl) lf_route= ;; esac
    done ;;
esac
case $lf_route:$version in
  elab:'gforth 0.'*) no_engine "$GFORTH is ${version%%$'\n'*}, which cannot run $1" ;;
esac
if [ -n "$lf_route" ]; then
  lf_command=$1 lf_entry_word="il-run 100 +"
  case $lf_command in
    elab | convert | warm | build | seeds) lf_entry_word="caller-shut $lf_command-run" ;;
    check) lf_entry_word="caller-shut text-check-run" ;;
  esac
  shift
  # elab, convert, warm, build and seeds run LeanForth's own words as machine code, made when they have loaded
  # (docs/design/MACHINE_CODE.md), on the engine and processor that this is for, but not
  # with --no-machine-code, which runs everything as Forth, --final too. (Not run: a small function takes less time than
  # making the machine code.)
  case $lf_route:${GFORTH##*/}:$HOSTTYPE in
    elab:gforth-fast*:x86_64) lf_code=-native ;;
    *) lf_code= ;;
  esac
  for lf_arg in "$@"; do
    case $lf_arg in --no-machine-code) lf_code= ;; esac
  done
  lf_args=() lf_path=
  while [ $# -gt 0 ]; do
    case $1 in
      --lean-path)
        [ $# -ge 2 ] || { printf 'leanforth %s: --lean-path needs a folder\n' "$lf_command" >&2; exit 4; }
        case $lf_command in build | seeds)   # (their imports come from -o and from --from alone)
          printf 'leanforth %s: it takes no --lean-path\n' "$lf_command" >&2; exit 4 ;;
        esac
        lf_path=$lf_path${lf_path:+:}$2; shift 2 ;;
      --seed | --seeds | --own-seeds | --compare | -o | --package | --all | --jobs | --results | --max-memory | --max-seconds | --free | --packed | --closed | --rested-on | --source | --limit | --loaders | --from | --out)
        lf_args+=("$1"); shift; [ $# -gt 0 ] && { lf_args+=("$1"); shift; } ;;
      -D) lf_args+=("$1"); shift; [ $# -gt 0 ] && { lf_args+=("$1"); shift; } ;;
      --* | -D*) lf_args+=("$1"); shift ;;
      *) break ;;
    esac
  done
  if [ -n "$lf_path" ]; then
    LEAN_PATH=$lf_path${LEAN_PATH:+:$LEAN_PATH}; export LEAN_PATH
  fi
  LEANFORTH_LAUNCHER=$root/bin/leanforth; export LEANFORTH_LAUNCHER   # elab --all --separate starts it
  # gforth-fast looks for the best of its ready-made combinations of words for every body it
  # compiles, and a run compiles 70,000 or more; without them it does 2 to 10 % less work
  # (docs/development/KERNEL_SPEED.md, section 19). Not for check, which gains nothing by it, nor
  # for plain gforth, which has none, nor on a processor where it was not measured.
  case ${GFORTH##*/}:$HOSTTYPE in
    gforth-fast*:x86_64) lf_quick=--ss-number=0 ;;
    *) lf_quick= ;;
  esac
  # warm (docs/user/WARM.md) reads its requests from standard input. Gforth takes this
  # process's place, so that whoever ends it ends the command itself; the status is its own.
  # So with build and seeds, which would go on writing files after this process had been ended.
  if [ "$lf_command" = warm ]; then
    exec "$GFORTH" ${lf_quick:+"$lf_quick"} -m 1G -d 64M -r 128M -l 64M \
      "$root/src/load/elab$lf_code.fs" -e "caller-shut warm-run (bye)" "${lf_args[@]}" "$@"
  fi
  if [ "$lf_command" = build ] || [ "$lf_command" = seeds ]; then
    exec "$GFORTH" ${lf_quick:+"$lf_quick"} -m 1G -d 64M -r 128M -l 64M \
      "$root/src/load/elab$lf_code.fs" -e "caller-shut $lf_command-run 100 - (bye)" "${lf_args[@]}" "$@" </dev/null
  fi
  "$GFORTH" ${lf_quick:+"$lf_quick"} -m 1G -d 64M -r 128M -l 64M "$root/src/load/$lf_route$lf_code.fs" \
    -e "$lf_entry_word (bye)" "${lf_args[@]}" "$@" </dev/null
  status=$?
  case $status in
    10[0-7]) exit $((status - 100)) ;;
    *)
      lf_start_report "leanforth: internal fault" "$status" ||
        printf 'leanforth: internal fault: Gforth ended with status %s\n' "$status" >&2
      exit 5
      ;;
  esac
fi

# Gforth's start-up options (scripts/gforth-options: the stack sizes, which
# src/front/ac-lt.fs's depth guard follows), the same for every engine.
lf_gforth_options "$root/scripts"
# check --olean (translation route slice 6d; docs/user/COMMAND_LINE.md, "Lean's module
# files"): the constants of module files written for the kernel need the runtime and the
# kernel bridge, bin/leanforth's own entry for it (src/load/olean.fs), and deeper data,
# return and locals stacks for the writer's recursion (a constant's dependencies before it,
# as lean4export recurses, and an expression's parts before it: cells of all three stacks
# for each level); bin/leanforth-checker refuses it (exit 4).
# A long check runs LeanForth's words, the checker's among them, as machine code
# (docs/design/MACHINE_CODE.md), which is made when they have loaded, in half a second: an
# export of 2 MB or more, --olean, or --machine-code. Its entry is the checker's command line
# without the front end, so not for a LeanForth text. Never with --no-machine-code, nor when a
# snapshot is written, which other runs believe, or a run record, the evidence of one check,
# nor with --checked (GFORTH may name gforth-fast all the same).
lf_long_check() {   # the arguments after check
  local long=false value=false argument
  case ${GFORTH##*/}:$HOSTTYPE in gforth-fast*:x86_64) ;; *) return 1 ;; esac
  for argument in "$@"; do
    if $value; then value=false; continue; fi
    case $argument in
      --no-machine-code | --save-snapshot | --record | --checked | --env | *.lf) return 1 ;;
      --machine-code | --olean) long=true ;;
      --snapshot) value=true ;;
      *) if [ -f "$argument" ] && [ "$(stat -Lc %s -- "$argument")" -ge 2000000 ]; then long=true; fi ;;
    esac
  done
  $long
}
if [ "${1:-}" = check ] && [ "$lf_entry" = "$root/src/main.fs" ]; then
  lf_code=
  if lf_long_check "${@:2}"; then
    lf_code=-native lf_entry=$root/src/load/check-native.fs lf_options="$lf_options -m 256M"
  fi
  for lf_arg in "$@"; do
    if [ "$lf_arg" = --olean ]; then
      lf_entry=$root/src/load/olean$lf_code.fs lf_options="$lf_options -d 64M -r 64M -l 16M"
    fi
  done
fi
# shellcheck disable=SC2086  # the options are words
"$GFORTH" $lf_options "$lf_entry" -e cli-main "$@" </dev/null
status=$?
case $status in
  10[0-6]) code=$((status - 100)) ;;
  *)
    # A Gforth that never started (a wrapper's fork refused, 254; an exec
    # that failed, 126 or 127) is said as such; any other status is Gforth's.
    lf_start_report "leanforth: internal fault" "$status" ||
      printf 'leanforth: internal fault: Gforth ended with status %s\n' "$status" >&2
    exit 5
    ;;
esac

if [ "$code" -eq 0 ] && { [ "${1:-}" = version ] || [ "${1:-}" = --version ]; }; then
  if [ -z "$commit" ]; then
    printf 'commit: unknown (not a git checkout)\n'
  elif $modified; then
    printf 'commit: %s (with local changes)\n' "$commit"
  else
    printf 'commit: %s\n' "$commit"
  fi
fi
exit "$code"
