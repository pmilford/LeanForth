#!/bin/sh
# In place of bin/leanforth for the unit tests of elab --all --separate (elab-runs.fs): called
# as "elab --packed MARK ... FILE", it answers by the file's name.
# As "elab --no-kept ... FILE", the run that answers where --kept cannot, it says its options.
if [ "$2" = --no-kept ]; then
  shift 2; echo "plain run: $*"
  case $* in *fine=1*) exit 0 ;; *gone=1*) exit 127 ;; *) exit 3 ;; esac
fi
mark=$3
for file; do :; done
answer() { printf 'said\n\n%s\n{"file":"%s"}\n%s %s\n' "$mark" "$file" "$mark" "$1"; exit "${1%% *}"; }
case $file in
good.lean) answer "0 fine" ;;
strange.lean)   # its report has "seeds": own when it was started with --own-seeds, else other
  case " $* " in *" --own-seeds "*) seeds=own ;; *) seeds=other ;; esac
  printf 'said\n\n%s\n{"seeds":"%s"}\n%s 0 fine\n' "$mark" "$seeds" "$mark" ;;
wrong.lean) answer "1 not fine" ;;
slow.lean) echo "so far"; exit 124 ;;
*) echo "no report"; exit 9 ;;
esac
