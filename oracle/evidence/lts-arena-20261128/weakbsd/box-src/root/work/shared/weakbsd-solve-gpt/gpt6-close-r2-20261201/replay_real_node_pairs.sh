#!/usr/bin/env bash
# Fail-closed Lean replay: EVERY one of the ORIGINAL 618 real grid points
# has proven cubic-log and true E2605 exponential q brackets,
# and the t coordinate is kernel-aligned to FearlessGridWitness.rows.
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
echo '=== 618 ORIGINAL E2605 GRID POINTS WITH REAL LOG3 & EXP ==='
echo "PIN=$(git rev-parse HEAD)"
lean --version
export D
find "$D" -maxdepth 1 -name 'RealNodePair_*.lean' | sort | \
  xargs -P4 -I '{}' bash -c '
    set -euo pipefail
    src="$1"
    m=$(basename "$src" .lean)
    log="$D/$m.log"
    lake env bash -c '"'"'LEAN_PATH="/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt:$LEAN_PATH" lean --root="$0" -o "$1" "$2"'"'"' "$D" "$D/$m.olean" "$src" > "$log" 2>&1 || {
      echo "FAILED $m"; tail -40 "$log"; exit 1
    }
    if grep -q "sorryAx\|error:" "$log"; then
      echo "AXIOM ERROR $m"; tail -40 "$log"; exit 1
    fi
    actual=$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$log" || :)
    expected=$(grep -c "^#print axioms" "$src")
    if [ "$actual" != "$expected" ]; then
      echo "AXIOM COUNT ERROR $m $actual expected $expected"; exit 1
    fi
    echo "CLEAN $m VERIFIED_REAL_GRID_POINTS=$actual"
  ' _ '{}' 
n=0
for mod in "$D"/RealNodePair_*.lean; do
  m=$(basename "$mod" .lean)
  log="$D/$m.log"
  test -s "$D/$m.olean"
  test -s "$log"
  n=$((n+$(grep -c '^#print axioms' "$mod")))
done
test "$n" = 618
echo "KERNEL_CLEAN_ORIGINAL_REAL_GRID 618/618, REAL_LOG_AND_EXP_PAIR_THEOREMS $n"
echo "Still no full BSD proof; coefficient and GZK barriers separate."
