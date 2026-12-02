#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_HORNER_20261201_1405
S=/root/work/shared/weakbsd-solve-gpt
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BIN=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/GPT6_AUDIT_20261201_1320:$S"
cd "$D"
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$BIN" --version
for f in FixedPointKernel HornerSound HornerScaleBounds PowerCertificate SparseHorner SparseNodeCertificate GapEncoding E2605SparseNodeSmoke E2605ActualCoefficientSmoke E2605SignedFourTerm E2605FourTermNegative E2605Prefix17 E2605Prefix17Sign; do
  "$BIN" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1
  if grep -Fq 'sorryAx' "$D/$f.replay.log"; then echo "BAD_AX=$f"; exit 3; fi
  echo "CLEAN=$f"
done
"$BIN" "$D/NumericToyProbe.lean" > "$D/NumericToyProbe.replay.log" 2>&1
cat "$D/NumericToyProbe.replay.log"
grep -q '^3000000$' "$D/NumericToyProbe.replay.log"
grep -q '^4000000$' "$D/NumericToyProbe.replay.log"
echo "SMOKE_TWO_TERM_VERIFIED: actual E2605 coefficients a1=1 and a17=2 and true exp at t=1"
"$BIN" "$D/NumericSignedProbe.lean" > "$D/NumericSignedProbe.replay.log" 2>&1
cat "$D/NumericSignedProbe.replay.log"
grep -q "8895500" "$D/NumericSignedProbe.replay.log"
grep -q "9000000" "$D/NumericSignedProbe.replay.log"
python3 - <<'PY'
S=10**6
q=999000
weights=[(1,16),(2,0)]
v=0
def lo(a,b):return a*b//S
def up(a,b):return (a*b+S-1)//S
for w,g in reversed(weights):
    p=S
    for _ in range(g):p=lo(p,q)
    v=lo(v,p)+w*S
p=S
for _ in range(1):p=lo(p,q)
v=lo(v,p)
print("INDEPENDENT_PYTHON_SPARSE_LOWER",v)
PY
sha256sum FixedPointKernel.lean HornerSound.lean HornerScaleBounds.lean PowerCertificate.lean SparseHorner.lean SparseNodeCertificate.lean GapEncoding.lean E2605SparseNodeSmoke.lean E2605ActualCoefficientSmoke.lean E2605SignedFourTerm.lean E2605FourTermNegative.lean E2605Prefix17.lean E2605Prefix17Sign.lean REPLAY.sh > SHA256SUMS
echo "FROZEN_REPLAY_SUCCESS; THE UNIVERSAL BSD CONJECTURE IS NOT PROVED"
