#!/usr/bin/env bash
# Fire whole-proof shots on the campaign box (ssh6:15138 instance 67380529; was ssh2:14146, /root/oai/lean) once the proof's imports are built there.
# Usage: bash rs37/fire_campaign.sh [--wait-min N] [--par K] A.lean [B.lean ...]   (run from solve-strongbsd-20261221/)
# Writes logs/<stem>.log for each file; prints errors=<n>, secs=<s> and the named goals per file.
# 12-22 /kbk process r1: (1) CONE GUARD - before firing, /root/job/cone_check.py checks all 15,745 cone oleans in
#   ~0.3 s and, if any are missing (a peer `lake build` deletes outputs mid-run), refills them with
#   /root/job/oai_direct_build.py first; (2) --par K fires K files at once; (3) every file is named literally in the
#   command line so the combo hook counts each shot. Never touches any other box.
set -u
touch "$(dirname "$0")/../graph/BOX-HOLD"   # 12-22: every fire refreshes the hold so box_deadline never destroys a box in use
KEY=~/.ssh/oracle_vast_ed25519
SSH="ssh -q -i $KEY -o StrictHostKeyChecking=no -o ConnectTimeout=20 -p 15138 root@ssh6.vast.ai"
SCP="scp -q -i $KEY -o StrictHostKeyChecking=no -P 15138"
WAIT=0
PAR=1
while [ $# -gt 0 ]; do
  case "$1" in
    --wait-min) WAIT=$2; shift 2;;
    --par) PAR=$2; shift 2;;
    *) break;;
  esac
done
NEED="OAI/NumberTheory/BSD/WeakBSD OAI/NumberTheory/ShaFiniteness/Comparator OAI/NumberTheory/EllipticRank/Main OAI/NumberTheory/RankCircuits/Analytic/HW/Radial"
TNEED="TauCeti/AlgebraicGeometry/EllipticCurve/MordellWeil/FinitelyGenerated TauCeti/RingTheory/DedekindDomain/AdicValuation/Completion ${EXTRA_TNEED:-}"
check='cd /root/oai/lean; for m in '"$NEED"'; do [ -f .lake/build/lib/lean/$m.olean ] || { echo MISSING $m; exit 1; }; done; for m in '"$TNEED"'; do [ -f .lake/packages/TauCeti/.lake/build/lib/lean/$m.olean ] || { echo MISSING $m; exit 1; }; done; echo READY'
end=$((SECONDS + WAIT * 60))
while :; do
  st=$($SSH "$check" 2>&1 | tail -1)
  [ "$st" = "READY" ] && break
  if [ $SECONDS -ge $end ]; then echo "IMPORTS NOT BUILT on campaign box: $st"; exit 3; fi
  sleep 120
done
# CONE GUARD: never fire on a cone a concurrent build has punched holes in
cg=$($SSH "python3 /root/job/cone_check.py" 2>&1)
echo "$cg" | head -3
if ! echo "$cg" | grep -q "^MISSING 0 "; then
  echo "CONE GUARD: refilling missing modules before firing"
  $SSH "cd /root/job && python3 /root/job/oai_direct_build.py OAI.NumberTheory.BSD.WeakBSD OAI.NumberTheory.ShaFiniteness.Comparator OAI.NumberTheory.EllipticRank.Main OAI.NumberTheory.RankCircuits.Analytic.HW.Radial --jobs 6 > /root/job/cone_refill.log 2>&1; tail -1 /root/job/cone_refill.log; python3 /root/job/cone_check.py | head -1"
fi
# IMPORT-AWARE REFILL (12-22 /kbk process r1): the fixed BSD cone list missed the modularity imports a peer
# `lake build` deleted (Arith.Local.Action, Modularity.EC.Basic, Modularity.EC.Tate) and 3 whole-proof fires died at
# 1:0. Every OAI module a shot imports is handed to the direct builder, which builds only what is missing.
imps=$(cat "$@" 2>/dev/null | grep -oE '^(public )?import OAI\.[A-Za-z0-9_.]+' | awk '{print $NF}' | sort -u | tr '\n' ' ')
if [ -n "$imps" ]; then
  echo "IMPORT REFILL: $imps"
  # 12-22 solve-3 step 12: capped at REFILL_SEC (default 180 s) - an OM31a fire once sat 9 min behind a deep
  # modularity-cone refill while its sibling shots waited; past the cap the fire goes ahead and the kernel names
  # any import that is still missing.
  $SSH "cd /root/job && timeout ${REFILL_SEC:-180} python3 /root/job/oai_direct_build.py $imps --jobs 6 > /root/job/import_refill.log 2>&1; echo REFILL_EXIT \$?; head -1 /root/job/import_refill.log; tail -1 /root/job/import_refill.log"
fi
# NAME GATE (12-22 /kbk process): a bare lemma name absent from the pinned Mathlib kills the fire after minutes of
# box time; graph/pin_index.py answers in ~0.6 s on the PC. A file with BARE-ABSENT names is held back
# unless FORCE_NAMES=1. NAMESPACED-ONLY names are printed (with the namespace that has them) but not held.
keep=()
for f in "$@"; do
  g=$(PYTHONUTF8=1 python -I graph/pin_index.py file "$f" 2>&1 | grep -E "^BARE-(ABSENT|NAMESPACED-ONLY)")
  nabs=$(echo "$g" | grep "^BARE-ABSENT" | awk '{print $2}' | tr -d ':')
  if [ "${nabs:-0}" != "0" ] && [ -z "${FORCE_NAMES:-}" ]; then
    echo "NAME GATE HELD $f: $(echo "$g" | grep '^BARE-ABSENT')"
  else
    keep+=("$f")
  fi
done
set -- "${keep[@]}"
[ $# -eq 0 ] && { echo "NAME GATE: nothing left to fire"; exit 4; }
# MEMORY CAP (12-22): an 8-wide fire beside an 8-job build OOM-killed 158 modules; cap K at MemAvailable / 5 GB
avail=$($SSH "awk '/MemAvailable/{print int(\$2/1048576)}' /proc/meminfo" 2>/dev/null | tail -1)
cap=$(( ${avail:-5} / 5 )); [ $cap -lt 1 ] && cap=1
if [ "$PAR" -gt "$cap" ]; then echo "MEM CAP: --par $PAR -> $cap (${avail} GB available)"; PAR=$cap; fi
mkdir -p logs
fire_one() {
  f="$1"; stem=$(basename "$f" .lean)
  $SCP "$f" root@ssh6.vast.ai:/root/oai/lean/"$stem".lean || { echo "PUSH FAILED $f"; return; }
  $SSH "cd /root/oai/lean && export PATH=\$HOME/.elan/bin:\$PATH && s=\$(date +%s) && timeout 1800 lake env lean $stem.lean > /root/$stem.log 2>&1; echo EXIT \$? secs \$(( \$(date +%s) - s )) >> /root/$stem.log"
  $SCP root@ssh6.vast.ai:/root/"$stem".log logs/"$stem".log
  {
    # /solve 5 step 11: a tactic that admits its goal (apply?, exact? fallbacks) leaves only a
    # "declaration uses `sorry`" warning - count it, so 2 errors + a hidden sorry never reads as progress
    sorries=$(grep -c 'declaration uses .sorry.' logs/$stem.log)
    echo "== $f errors=$(grep -c ': error' logs/$stem.log) sorry=$sorries $(tail -1 logs/$stem.log)"
    [ "$sorries" -gt 0 ] && echo "NOT CLEAN: $sorries declaration(s) admitted by sorry - $(grep -m1 'declaration uses .sorry.' logs/$stem.log | cut -c1-120)"
    grep -m1 ': error' logs/"$stem".log | cut -c1-240
    grep -E '^case Q2a_' logs/"$stem".log | sort -u | tr '\n' ' '; echo
  } > logs/"$stem".summary
}
running=0
for f in "$@"; do
  fire_one "$f" &
  running=$((running + 1))
  if [ $running -ge "$PAR" ]; then wait -n 2>/dev/null || wait; running=$((running - 1)); fi
done
wait
for f in "$@"; do cat logs/"$(basename "$f" .lean)".summary 2>/dev/null; done
