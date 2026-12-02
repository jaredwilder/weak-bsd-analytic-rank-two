#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_MIRACLE_CAMPAIGN_1830
S=/root/work/shared/weakbsd-solve-gpt
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BIN=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
# Project modules before the shared dirs: avoids inconsistent shadow reductions.
export LEAN_PATH="$D:$BASE:$S/campaign2:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S/GPT6_CAMPAIGN_20261130:$S"
cd "$D"
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$BIN" --version
echo "CLEAN_COMPILATION:"
for f in LogProbe LogResidue BSDLogBridge BSDLogMesh PrimeToLog LogControls LogUniqueness Degree1000Miracle; do
  "$BIN" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1
  if grep -Fq 'sorryAx' "$D/$f.replay.log"; then
    echo "BAD_AX: $f"
    exit 2
  fi
  echo "CLEAN: $f"
done
"$BIN" -o "$D/FearlessCorrectedModularity.olean" "$D/FearlessCorrectedModularity.lean" > "$D/FearlessCorrectedModularity.replay.log" 2>&1
if grep -Fq 'sorryAx' "$D/FearlessCorrectedModularity.replay.log"; then exit 3; fi
echo "CLEAN CREDITED DEPENDENCY: FearlessCorrectedModularity"
"$BIN" -o "$D/CorrectedBSDGrand.olean" "$D/CorrectedBSDGrand.lean" > "$D/CorrectedBSDGrand.replay.log" 2>&1
if grep -Fq 'sorryAx' "$D/CorrectedBSDGrand.replay.log"; then exit 4; fi
echo "CLEAN: CorrectedBSDGrand"
echo "NEGATIVE_AXIOM_CONTROL:"
"$BIN" "$D/CheckContinuation.lean" > "$D/CheckContinuation.replay.log" 2>&1
if ! grep -Fq "HasseWeil.exists_hasMeromorphicContinuation' depends on axioms: [propext, sorryAx" "$D/CheckContinuation.replay.log"; then
  echo "NEGATIVE AXIOM CONTROL NOT VERIFIED"; exit 5
fi
echo "REJECTED admitted HasseWeil existence lemma: sorryAx confirmed"
echo "FULL_TARGET_SHOT:"
set +e
"$BIN" "$D/WholeNoAxiomTry.lean" > "$D/WholeNoAxiomTry.replay.log" 2>&1
ec=$?
set -e
if [ "$ec" -eq 0 ]; then
  echo "UNEXPECTED WHOLE TARGET SUCCESS; manual audit needed"; exit 6
fi
if ! grep -Fq 'UNPROVED: universal normalized modular cuspform' "$D/WholeNoAxiomTry.replay.log"; then exit 7; fi
if ! grep -Fq 'UNPROVED: central log-residue' "$D/WholeNoAxiomTry.replay.log"; then exit 8; fi
echo "ERROR: full target rejected at BOTH explicit universal gaps"
if ! grep -Fq 'OPEN: derive exact rank from arithmetic Euler coefficients' "$D/RankWallTry.log"; then exit 9; fi
echo "ERROR: independent arithmetic rank wall, earlier original run"
echo "NUMERICAL_READBACK:"
python3 - <<'PY'
import json
D='/root/work/shared/weakbsd-solve-gpt/GPT6_MIRACLE_CAMPAIGN_1830/'
a={x['curve']:x for x in map(json.loads,open(D+'logresidue_numerics.jsonl'))}
b={x['curve']:x for x in map(json.loads,open('/root/work/shared/weakbsd-solve-gpt/campaign2/ResidueExperiment.jsonl'))}
assert len(a)==5
errors=[]
for k,x in a.items():
  expected=x['rank_scoring_only']
  q={r['t']:r['residue'] for r in b[k]['checks']}
  for r in x['estimates']:
    errors.append(abs(r['residue']-q[r['t']]))
  assert abs(x['estimates'][-1]['residue']-expected)<.5
print("CROSSCHECK=PASS curves=5 comparisons=25 max_difference=",max(errors),
      "numerical_only=True")
PY
echo "SOURCE_RECEIPTS:"
sha256sum LogProbe.lean LogResidue.lean BSDLogBridge.lean BSDLogMesh.lean PrimeToLog.lean LogControls.lean LogUniqueness.lean Degree1000Miracle.lean CorrectedBSDGrand.lean WholeNoAxiomTry.lean RankWallTry.lean REPLAY.sh > SHA256SUMS
sha256sum "$S/campaign2/PrimeLog.lean" "$S/GPT6Step02FullAnalyticBridge.lean" "$S/FearlessCorrectedModularity.lean" "$S/GPT6_CAMPAIGN_20261130/MeshProof.lean" > DEPENDENCIES_SHA256SUMS
cat SHA256SUMS
echo "DONE: nine own CLEAN sources + credited CLEAN dependency, one whole-target ERROR, one hard-rank ERROR; full theorem OPEN"
