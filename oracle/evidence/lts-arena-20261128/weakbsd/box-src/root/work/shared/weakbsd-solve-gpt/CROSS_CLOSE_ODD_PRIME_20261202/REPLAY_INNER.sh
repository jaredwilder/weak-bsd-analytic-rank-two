#!/usr/bin/env bash
set -euo pipefail
cd "$N"
build() {
  local m="$1"
  lean --root="$N" -o "$N/$m.olean" "$N/$m.lean" > "$N/$m.replay.log" 2>&1 || { cat "$N/$m.replay.log"; return 1; }
  echo "PASS $m"
}
pair() {
  build "$1" & local a=$!
  build "$2" & local b=$!
  local rc=0
  wait "$a" || rc=1
  wait "$b" || rc=1
  return "$rc"
}
pair TriplingPolynomial FiniteMatrixFacts
pair TriplingGroup ResidualScalar
build ActualTripleDescent
build KrullKummer
pair SahRestriction ResidualThree
build ResidualCard
build ResidualExact
build ScalarTransport
build ActualRestriction
build Heegner31Residual
build FiniteLevel
build ResidualFiniteLevel
python3 AUDIT.py .replay.log
