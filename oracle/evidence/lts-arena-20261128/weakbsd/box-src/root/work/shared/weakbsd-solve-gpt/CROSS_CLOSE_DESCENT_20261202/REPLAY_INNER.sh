#!/usr/bin/env bash
set -euo pipefail
start=$(date +%s)
build() {
  local m=$1 t=$SECONDS
  lean --root="$D" -o "$D/$m.olean" "$D/$m.lean" > "$D/$m.replay.log" 2>&1 || { cat "$D/$m.replay.log"; return 1; }
  echo "PASS $m seconds=$((SECONDS-t))"
}
pair() {
  build "$1" & local a=$!
  build "$2" & local b=$!
  local rc=0
  wait "$a" || rc=1
  wait "$b" || rc=1
  return "$rc"
}
pair DescentCore KummerFp
pair DescentRank KummerCore
pair KummerLift DerivativeOperator
pair EllipticGalois DerivedCocycle
pair EllipticKummer ThreeTorsion
pair EllipticDescent DescentControls
build E2605Descent
python3 "$D/AUDIT.py" replay
echo "FULL_REPLAY_SECONDS=$(( $(date +%s) - start ))"
