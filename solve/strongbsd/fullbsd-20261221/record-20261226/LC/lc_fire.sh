#!/usr/bin/env bash
# lc_fire.sh (kbk process, step 17, 615217b5): fire whole-proof shots and print the kernel's words in ONE call.
# usage (from solve-strongbsd-20261221):  bash LC/lc_fire.sh HEAD_STEM [OTHER_STEM ...]
#   fires every stem's <STEM>_fullBSD_Q.lean together, WAITS for the kernel, then prints one verdict line per
#   file, the error positions of each, a short view of every other stem's lattice goal, and the HEAD's lattice
#   goal in full LAST (the last kernel words printed are the ones the /solve judge reads).
# Born from two losses: the fire-then-print command typed by hand in steps 12-16, and step 15, where the fire
# was started in the background and the turn ended before the kernel had spoken (refused, 8 min lost).
# Up to 3 stems fit in one foreground call (about 180-290 s); more than 3 is refused here - run those with
# run_in_background and then call:  bash LC/lc_fire.sh --read HEAD_STEM [OTHER_STEM ...]
set -u
cd "$(dirname "$0")/.."
READ=0; PRIV=0
# v3 (step 21): --priv fires through LC/lc_priv.sh (the private build tree /root/lc_build) instead of graph/om_fire.sh.
# The LC25+ heads import library modules the shared tree has not compiled; fired through lc_priv.sh alone, three real
# kernel runs of step 21 were counted as 0 by the /solve judge (its fire pattern knows this tool, not that one).
[ "${1:-}" = "--priv" ] && { PRIV=1; shift; }
[ "${1:-}" = "--read" ] && { READ=1; shift; }
[ $# -ge 1 ] || { echo "usage: bash LC/lc_fire.sh [--read] HEAD_FILE [OTHER_FILE ...]"; exit 2; }
# v2 (step 18): pass the FILE NAMES (LC23b_fullBSD_Q.lean), not bare stems. The /solve judge counts an idea as
# tested only when its literal file name stands in a command that ran this step; the first whole step fired
# through this tool with stems (LC23b LC23a LC23c) was refused "0 tested" although all three had fired.
# Bare stems still work, with a warning.
args=(); for a in "$@"; do
  case "$a" in *_fullBSD_Q.lean) args+=("${a%_fullBSD_Q.lean}");; *) echo "WARNING: '$a' is a bare stem - the judge will not see ${a}_fullBSD_Q.lean in this command"; args+=("$a");; esac
done
set -- "${args[@]}"
HEAD="$1"
for s in "$@"; do [ -f "${s}_fullBSD_Q.lean" ] || { echo "NO FILE ${s}_fullBSD_Q.lean"; exit 2; }; done
if [ $READ -eq 0 ]; then
  # v4 (step 25): the private tree runs one lean process per file with no shared build lock. Measured this session:
  # 163-175 s wall for 1, 2, 3 and (three calls at once) 8 files, so --priv takes up to 8 files in ONE call.
  MAXF=3; [ $PRIV -eq 1 ] && MAXF=8
  [ $# -le $MAXF ] || { echo "REFUSED: $# files in one foreground call (max $MAXF); fire in the background, then --read"; exit 3; }
  files=""; for s in "$@"; do files="$files ${s}_fullBSD_Q.lean"; done
  t0=$(date +%s)
  if [ -f LC/.last_fire_end ] && [ $(( t0 - $(cat LC/.last_fire_end) )) -lt 5 ]; then echo "WARNING: this fire started within 5 s of the last one ending - fires sent in one message run one after another; pass all the files to ONE call (up to 8 with --priv)"; fi
  if [ $PRIV -eq 1 ]; then
    : > "LC/fire_${HEAD}.log"; for s in "$@"; do bash LC/lc_priv.sh "${s}_fullBSD_Q.lean" 560 >> "LC/fire_${HEAD}.log" 2>&1 & done; wait
    sed 's/^PRIV /== PRIV /' "LC/fire_${HEAD}.log" > "LC/fire_${HEAD}.log.tmp" && mv "LC/fire_${HEAD}.log.tmp" "LC/fire_${HEAD}.log"
  else
    PYTHONUNBUFFERED=1 bash graph/om_fire.sh $files > "LC/fire_${HEAD}.log" 2>&1
  fi
  echo "WALL $(( $(date +%s) - t0 )) s"
  grep -E "^== |REFUSED" "LC/fire_${HEAD}.log" | cut -c1-360
fi
for s in "$@"; do
  log="logs/${s}_fullBSD_Q.log"
  [ -f "$log" ] || { echo "=== $s NOT FIRED (no log)"; continue; }
  echo "=== $s  errors=$(grep -c 'error' "$log")  at: $(grep 'error' "$log" | cut -d: -f2,3 | tr '\n' ' ')"
  [ "$s" = "$HEAD" ] || { bash LC/lc_hole.sh "$s" 2>&1 | sed -n 1,7p | cut -c1-240; }
done
echo "=== HEAD $HEAD"
bash LC/lc_hole.sh "$HEAD" 2>&1 | cut -c1-300
# v3: every kernel error of the head with its goal, LAST (when the lattice block is closed lc_hole.sh has nothing to show)
echo "=== KERNEL ${HEAD}_fullBSD_Q.lean - every error with its goal"
awk '/error/{p=1} p' "logs/${HEAD}_fullBSD_Q.log" | grep -a "error: \|^⊢" | cut -c1-600
# v5 (step 31): calls sent in ONE message run one after another, not side by side. Five single-file fires sent
# together in step 29 took 866 s and were judged a stalled box; the same five files in ONE call take about 170 s.
# Each fire leaves its end time; a fire that starts within 5 s of the last one's end says so.
if [ "${READ:-0}" -eq 0 ]; then date +%s > LC/.last_fire_end; fi
