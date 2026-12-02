#!/bin/bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
T=$S/GPT6_FINAL_ROOT_ONLY_20261202_2011
source "$T/ENV.sh"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S" && sha256sum -c "$T/PEER_SOURCE_SHA256SUMS") > "$T/PEER_SOURCE_CHECK.log"
(cd "$T" && sha256sum -c OWN_SOURCE_SHA256SUMS) > "$T/OWN_SOURCE_CHECK.log"
lake env lean --root="$T" "$T/FinalInputAudit.lean" > "$T/FinalInputAudit.replay.log" 2>&1
python3 "$T/AUDIT.py" "$T"
for m in FinalE2605AllMathAttack FinalRawE32DerivativeClose FinalUnrestrictedAllCurvesClose; do
  set +e
  lake env lean --root="$T" "$T/failed/$m.lean" > "$T/failed/$m.replay.log" 2>&1
  c=$?
  set -e
  grep -Eq 'sorryAx|could not close the goal' "$T/failed/$m.replay.log" || { echo "Missing honest root rejection $m"; exit 1; }
  echo "NO_KERNEL_ROOT $m exit_code=$c"
done
echo 'PAPER_E2605_BSD_PROOF_USES_PUBLISHED_GZK; LEAN_E2605_AND_UNIVERSAL_FINAL_ROOTS_REJECTED'
