#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/CROSS_CLOSE_SYMBOL_20261201
cd "$D"
sha256sum -c SHA256SUMS
python3 symbol.py > symbol.replay.log
diff -u symbol.log symbol.replay.log
python3 cert.py > cert.replay.log
sha256sum -c SHA256SUMS
gp -fq twist.gp > twist.replay.log
diff -u twist.log twist.replay.log
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_MOMENT1_20261201_1745:$BASE:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --root="$D" -o "$D/CrossCloseSymbols.olean" "$D/CrossCloseSymbols.lean" > "$D/CrossCloseSymbols.replay.log" 2>&1
cat "$D/CrossCloseSymbols.replay.log"
! grep -Eq 'sorryAx|error:' "$D/CrossCloseSymbols.replay.log"
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$D/CrossCloseSymbols.replay.log")" = 2
set +e
lake env lean --root="$D" "$D/FullCloseStrike.lean" > "$D/FullCloseStrike.replay.log" 2>&1
rc=$?
set -e
test "$rc" = 1
grep -q sorryAx "$D/FullCloseStrike.replay.log"
grep -q 'could not close the goal' "$D/FullCloseStrike.replay.log"
echo "REPLAY PASS: certified linear relations; expected FULL TARGET FAILURE"
