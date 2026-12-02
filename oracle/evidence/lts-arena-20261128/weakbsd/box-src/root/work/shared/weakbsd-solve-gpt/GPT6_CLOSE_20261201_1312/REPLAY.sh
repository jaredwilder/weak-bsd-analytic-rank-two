#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312
S=/root/work/shared/weakbsd-solve-gpt
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BIN=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S"
cd "$D"
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$BIN" --version
echo "CLEAN_COMPILATION:"
for f in GridBounds GridIntegral GZKReduction GZKThirdOnly GZKExplicit2605 GZKPositiveHalf PositiveHalfTwoInput GridWholeCertificate ActualEulerTail GeometricTailMono DirectFiniteCertificate; do
  "$BIN" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1
  if grep -Fq 'sorryAx' "$D/$f.replay.log"; then
    echo "BAD_TRANSITIVE_AX: $f"
    exit 2
  fi
  echo "CLEAN: $f"
done
echo "FROZEN_WHOLE_TARGET_SHOT:"
set +e
"$BIN" "$D/WholeOriginalTry.lean" > "$D/WholeOriginalTry.replay.log" 2>&1
ec=$?
set -e
if [ "$ec" -eq 0 ]; then
  echo "UNEXPECTED_FULL_SUCCESS: MANUAL_AUDIT_REQUIRED"; exit 3
fi
for needle in 'FearlessJet.Rapid' 'case hvan' 'case hne' 'sorryAx'; do
  if ! grep -Fq "$needle" "$D/WholeOriginalTry.replay.log"; then
    echo "WHOLE_FAILURE_AUDIT_INCOMPLETE: $needle"; exit 4
  fi
done
echo "WHOLE TARGET: ERROR; universal rapidity and exact rank moments remain unproved"
echo "RATIONAL_COMPUTATION_REPLAY:"
python3 "$S/Fearless2605Interval.py" > "$D/independent_interval.replay.json"
cmp "$D/independent_interval.replay.json" "$S/Fearless2605Interval.log"
python3 - "$D" "$S" <<'PY'
import json,sys
D,S=sys.argv[1:]
x=json.load(open(D+'/independent_interval.replay.json'))
assert x['K']==100000 and x['nodes']==618
assert x['full_M3_integer_enclosure'][0]>0
assert x['coefficient_sha256']=='bacd610634ceeeb71af67c25f58fa05f6326439f8989535e71adc8aa184da2c9'
for name in ['H8','H16']:
 p=S+'/gpt6-close-20261201/E2605_M3_interval_'+name+'.json'
 v=json.load(open(p))
 assert v['positive_lower_bound'] is True
 a,b=v['total_moment_interval_integer']
 assert a>0
 assert max(a,x['full_M3_integer_enclosure'][0]) <= min(b,x['full_M3_integer_enclosure'][1])
print('RATIONAL_EXTERNAL_CROSSCHECK=PASS, 3 overlapping positive enclosures')
print('KERNEL_VERIFIED_RATIONAL_ARITHMETIC=False; GZK_FORMALIZED=False')
PY
echo "SHA256_RECEIPTS:"
sha256sum GridBounds.lean GridIntegral.lean GZKReduction.lean GZKThirdOnly.lean GZKExplicit2605.lean GZKPositiveHalf.lean PositiveHalfTwoInput.lean GridWholeCertificate.lean ActualEulerTail.lean GeometricTailMono.lean DirectFiniteCertificate.lean WholeOriginalTry.lean REPLAY.sh > SHA256SUMS
sha256sum "$S/FearlessExplicitClose.lean" "$S/FearlessExplicit2605.lean" "$S/FearlessClose2605Upper.lean" "$S/FearlessSeriesBracket.lean" "$S/FearlessMomentGrid.lean" "$S/Fearless2605Interval.py" > DEPENDENCIES_SHA256SUMS
echo "DONE: 11 own CLEAN Lean modules + credited dependencies; exact full target ERROR. E2605 restricted closure still conditional on formal GZK + Lean-certified interval."
