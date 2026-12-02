#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_TUNNELL_EXACT_20261201_2005
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
export LEAN_PATH="$D:/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
if test -f "$D/PEER_SHA256SUMS"; then
  (cd /root/work/shared/weakbsd-solve-gpt; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
fi
for M in TunnellFullSolutionEquivalence TunnellGlobalFiniteSet TunnellExactCardinality TunnellDualKernelAudit; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -50 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for name in 'every_signed_ternary_solution_in_its_unique_cell' 'distinct_cells_disjoint'; do
  grep -Fq "$name' depends on axioms:" "$D/TunnellFullSolutionEquivalence.replay.log" || { echo "FAIL_MISSING_AUDIT $name"; exit 1; }
done
for name in 'tunnellAllSolutionSet_iff_equation' 'E80755_actual_integer_representations_nonzero_discrepancy' 'peer_and_ours_80755_exact_full_count'; do
  grep -Fq "$name' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AUDIT $name"; exit 1; }
done
echo 'INDEPENDENT_E80755_FULL_INTEGER_TUNNELL_COUNT_KERNEL_PASS'
