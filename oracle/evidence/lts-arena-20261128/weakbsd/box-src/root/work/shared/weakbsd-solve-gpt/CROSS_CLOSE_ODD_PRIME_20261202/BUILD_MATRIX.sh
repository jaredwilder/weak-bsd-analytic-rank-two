#!/usr/bin/env bash
set -euo pipefail
source /root/work/shared/weakbsd-solve-gpt/CROSS_CLOSE_ODD_PRIME_20261202/ENV.sh
lake env lean --root="$N" -o "$N/FiniteMatrixFacts.olean" "$N/FiniteMatrixFacts.lean" > "$N/FiniteMatrixFacts.log" 2>&1
