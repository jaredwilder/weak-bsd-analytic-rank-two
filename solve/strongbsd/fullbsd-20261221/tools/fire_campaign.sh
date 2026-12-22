#!/usr/bin/env bash
# Fire whole-proof shots on the campaign box (ssh2:14146, /root/oai/lean) once the proof's imports are built there.
# Usage: bash rs37/fire_campaign.sh [--wait-min N] A.lean [B.lean ...]   (run from solve-strongbsd-20261221/)
# Writes logs/<stem>.log for each file; prints errors=<n> per file. Never touches any other box.
set -u
KEY=~/.ssh/oracle_vast_ed25519
SSH="ssh -q -i $KEY -o StrictHostKeyChecking=no -o ConnectTimeout=20 -p 14146 root@ssh2.vast.ai"
SCP="scp -q -i $KEY -o StrictHostKeyChecking=no -P 14146"
WAIT=0
if [ "${1:-}" = "--wait-min" ]; then WAIT=$2; shift 2; fi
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
mkdir -p logs
for f in "$@"; do
  stem=$(basename "$f" .lean)
  $SCP "$f" root@ssh2.vast.ai:/root/oai/lean/"$stem".lean || { echo "PUSH FAILED $f"; continue; }
  $SSH "cd /root/oai/lean && export PATH=\$HOME/.elan/bin:\$PATH && timeout 1800 lake env lean $stem.lean > /root/$stem.log 2>&1; echo EXIT \$? >> /root/$stem.log"
  $SCP root@ssh2.vast.ai:/root/"$stem".log logs/"$stem".log
  echo "== $f errors=$(grep -c ': error' logs/$stem.log) $(tail -1 logs/$stem.log)"
  grep -m1 ': error' logs/"$stem".log | cut -c1-240
done
