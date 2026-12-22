#!/bin/bash
# SLIM FIRE (/kbk process r4, 12-22): fire a whole-proof shot that imports OpenAI's Proofs/ZetaAndCurvePeriods WITHOUT
# waiting for that 9,863-module build. Pushes SHOT.lean, runs graph/compose_slim2.py on the box (exact .ilean resolver:
# the .assembled closure of ModularityTheorem.assembled inlined, every called constant imported from its built module),
# pulls <stem>s_fullBSD_Q.lean home, checks the frozen statement hash, fires it with graph/om_fire.sh.
# Measured: ALC1g 56 s to a kernel verdict vs a 2 h+ build still running.  Usage: bash graph/slim_fire.sh OM31a_fullBSD_Q.lean
set -u
cd "$(dirname "$0")/.."
K="$HOME/.ssh/oracle_vast_ed25519"; O=(-q -i "$K" -o StrictHostKeyChecking=no -o ConnectTimeout=30)
H=$(grep -oE '^H=[^;]+' graph/om_fire.sh | cut -d= -f2); P=$(grep -oE 'P=[0-9]+' graph/om_fire.sh | head -1 | cut -d= -f2)
D=/root/oai/lean
for f in "$@"; do
  s=$(basename "${f%.lean}"); base=${s%_fullBSD_Q}; out=${base}s_fullBSD_Q.lean
  grep -q 'Proofs.ZetaAndCurvePeriods' "$f" || { echo "SLIM SKIP $f: no ZetaAndCurvePeriods import (fire it with om_fire.sh)"; continue; }
  scp "${O[@]}" -P "$P" graph/compose_slim2.py "$f" "$H:$D/" || { echo "PUSH FAILED $f"; continue; }
  ssh "${O[@]}" -p "$P" "$H" "cd $D && rm -f $out && python3 -u compose_slim2.py $(basename "$f") $out" > "logs/${base}s_compose.out" 2>&1
  tail -1 "logs/${base}s_compose.out"
  grep -q '^WROTE' "logs/${base}s_compose.out" || { echo "SLIM COMPOSE FAILED $f (logs/${base}s_compose.out)"; continue; }
  scp "${O[@]}" -P "$P" "$H:$D/$out" ./ || { echo "PULL FAILED $out"; continue; }
  h0=$(python "C:/Users/jared/AppData/Local/Temp/claude/s/941112949444/scratchpad/stmt_hash.py" "$f" 2>/dev/null | awk '{print $1}')
  h1=$(python "C:/Users/jared/AppData/Local/Temp/claude/s/941112949444/scratchpad/stmt_hash.py" "$out" 2>/dev/null | awk '{print $1}')
  [ -n "$h0" ] && [ "$h0" = "$h1" ] || { echo "SLIM HASH DRIFT $f $h0 -> $out $h1: refused"; continue; }
  echo "SLIM OK $out (statement hash $h1)"
  bash graph/om_fire.sh "$out"
done
