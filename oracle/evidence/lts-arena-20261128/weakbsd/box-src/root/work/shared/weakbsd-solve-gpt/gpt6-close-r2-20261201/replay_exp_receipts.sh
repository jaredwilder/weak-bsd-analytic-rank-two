#!/usr/bin/env bash
# Full 618 actual E2605 exponential endpoint certifications (4 independent
# Lean workers), each source checks both ℚ Taylor/power comparisons and
# the true real exp(-C*t) result. No sorry or unverified numerical oracle.
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
echo '=== 618 TRUE E2605 EXPONENTIAL q ENDPOINT RECEIPTS ==='
echo "PIN=$(git rev-parse HEAD)"
lean --version
export D
find "$D" -maxdepth 1 -name 'ExpReceipt_*.lean' | sort | \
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
    echo "CLEAN $m VERIFIED_LEAN_THEOREMS=$actual"
  ' _ '{}' 
n=0
for mod in "$D"/ExpReceipt_*.lean; do
  m=$(basename "$mod" .lean)
  log="$D/$m.log"
  test -s "$D/$m.olean"
  test -s "$log"
  n=$((n+$(grep -c '^#print axioms' "$mod")))
done
test "$n" = 1236
echo "KERNEL_CLEAN_TRUE_EXP_BRACKETS 618/618, DECLARATIONS $n"
echo "Still no full BSD proof; coefficient and GZK barriers separate."
