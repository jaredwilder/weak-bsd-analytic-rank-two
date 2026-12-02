#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130
S=/root/work/shared/weakbsd-solve-gpt
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D:$S/fearless-build:$BASE:$S"
cd "$D"
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$B" --version
echo "CLEAN_LEAN_BEGIN"
for f in MeshProof PrimePowerRecurrence EigenformBridge DiscreteBSD LocalToContinuation MeshControls FiniteMeshCounterexample; do
  "$B" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1
  if grep -Fq 'sorryAx' "$D/$f.replay.log"; then
    echo "BAD_AX: $f"
    exit 2
  fi
  if grep -Eq '(^|[^A-Za-z])sorry([^A-Za-z]|$)' "$D/$f.lean"; then
    echo "BAD_SOURCE: $f"
    exit 3
  fi
  echo "CLEAN: $f"
done
echo "ARCHIVED_FAILURE_RECEIPTS_BEGIN"
# Higher-rank tactics can consume unbounded search resources. They were fired
# separately, and ERROR/sorryAx receipts are preserved in *.log. Do not
# indiscriminately rerun expensive tactic searches on the shared machine.
for f in HardRankAttack FullTargetAttack; do
  if ! grep -Fq 'error:' "$D/$f.log"; then
    echo "MISSING_HARD_FAILURE_RECEIPT: $f"
    exit 4
  fi
  if ! grep -Fq 'sorryAx' "$D/$f.log"; then
    echo "MISSING_AXIOM_AUDIT_FOR_FAILED_FILE: $f"
    exit 5
  fi
  echo "ARCHIVED_ERROR: $f (verified previous kernel failure, not replayed)"
done
echo "SOURCE_RECEIPTS"
sha256sum MeshProof.lean DiscreteBSD.lean PrimePowerRecurrence.lean EigenformBridge.lean LocalToContinuation.lean MeshControls.lean FiniteMeshCounterexample.lean HardRankAttack.lean FullTargetAttack.lean REPLAY.sh > SHA256SUMS
cat SHA256SUMS
echo "COMPLETE: 7 clean sources replayed, 2 archived earlier kernel failures validated; NO SOLUTION CLAIMED"
