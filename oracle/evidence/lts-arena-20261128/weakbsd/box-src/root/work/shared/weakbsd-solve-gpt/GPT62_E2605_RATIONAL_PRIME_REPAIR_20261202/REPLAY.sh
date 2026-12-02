#!/usr/bin/env bash
set -euo pipefail
F="$(cd "$(dirname "$0")" && pwd)"
source "$F/ENV.sh"
[[ "$(git rev-parse HEAD)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
(cd "$F"; sha256sum -c SHA256SUMS)
(cd "$S"; sha256sum -c "$F/PEER_SHA256SUMS")
lake env bash -c 'export LEAN_PATH="$F:$LEAN_PATH"; lean --root="$F" -o "$F/ActualE2605RationalSplitPrimeClosed.olean" "$F/ActualE2605RationalSplitPrimeClosed.lean"' > "$F/ActualE2605RationalSplitPrimeClosed.replay.log" 2>&1
if grep -Eq 'sorryAx|declaration uses .sorry.|error:|error\(|PANIC' "$F/ActualE2605RationalSplitPrimeClosed.replay.log"; then cat "$F/ActualE2605RationalSplitPrimeClosed.replay.log"; exit 1; fi
cnt="$(grep -c 'depends on axioms:' "$F/ActualE2605RationalSplitPrimeClosed.replay.log")"
[[ "$cnt" == 5 ]]
if grep 'depends on axioms:' "$F/ActualE2605RationalSplitPrimeClosed.replay.log" | sed -E 's/.*depends on axioms: \[//;s/\]//;s/propext|Classical.choice|Quot.sound|,| //g' | grep -q '[^[:space:]]'; then echo 'UNEXPECTED AXIOM'; exit 1; fi
echo 'E2605_UNCONDITIONAL_INFINITE_DISTINCT_RATIONAL_BASE_KUMMER_SEPARATING_PRIMES__5_AUDITS__KERNEL_PASS_BSD_OPEN'
