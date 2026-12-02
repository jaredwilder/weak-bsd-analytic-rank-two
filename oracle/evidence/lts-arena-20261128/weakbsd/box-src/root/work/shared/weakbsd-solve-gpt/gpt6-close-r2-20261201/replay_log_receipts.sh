#!/usr/bin/env bash
# Fail-closed Lean kernel replay of every ORIGINAL 618 fixedpoint
# log^3 witness node over Q, 78 source modules, ~8 each.
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
echo '=== 618 E2605 REAL LOG ENDPOINT RECEIPTS ==='
echo "PIN=$(git rev-parse HEAD)"
lean --version
n=0
for mod in "$D"/LogReceipt_*.lean; do
  name=$(basename "$mod" .lean)
  log="$D/$name.log"
  lake env bash -c 'LEAN_PATH="/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt:$LEAN_PATH" lean --root="$0" -o "$1" "$2"' "$D" "$D/$name.olean" "$mod" > "$log" 2>&1 || {
    echo "LEAN_COMPILE_FAILED $name"; tail -45 "$log"; exit 1;
  }
  if grep -q 'sorryAx\|error:' "$log"; then
    echo "AXIOM_AUDIT_FAILED $name"; tail -45 "$log"; exit 1
  fi
  count=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$log" || :)
  expected=$(grep -c '^#print axioms' "$mod")
  test "$count" = "$expected" || {
    echo "AXIOM_COUNT_FAIL $name $count $expected"; exit 1;
  }
  n=$((n+count))
  echo "CLEAN $name CHECKED_NODES=$n" 
done
test "$n" = 618
echo "KERNEL_CLEAN_LOG3_NODES 618 OF 618"
echo 'No BSD solve claimed; these are finite logarithm weights only.'
