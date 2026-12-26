#!/usr/bin/env bash
# lc_priv.sh (step 20, 615217b5): check one Lean file on the campaign box against the PRIVATE build tree
# /root/lc_build (the shared tree mirrored as symlinks + the modules compiled by LC/box_private_build.py, among them
# the library's whole twist chain up to Proofs.JointPeriods).
# usage (from solve-strongbsd-20261221):  bash LC/lc_priv.sh FILE.lean [timeout_seconds]
# Log comes home to logs/<stem>.log with an EXIT line; no EXIT line = NOT FIRED. The shared tree is only read.
set -u
cd "$(dirname "$0")/.."
K="$HOME/.ssh/oracle_vast_ed25519"; O=(-q -i "$K" -o StrictHostKeyChecking=no); H=root@ssh6.vast.ai; P=15138
f="$1"; s=$(basename "${f%.lean}"); T="${2:-500}"
[ -f "$f" ] || { echo "NO FILE $f"; exit 2; }
t0=$(date +%s)
scp "${O[@]}" -P $P "$f" $H:/root/lc_build/probe/$s.lean || { echo "PUSH FAILED"; exit 2; }
# lean must start in the project folder (the toolchain file lives there; from /root/lc_build/probe elan answers
# "no default toolchain configured" - first run, step 20); the file and its log stay in the private folder.
timeout $((T+30)) ssh "${O[@]}" -p $P $H "cd /root/oai/lean; export PATH=/root/.elan/bin:\$PATH; LP=\$(lake env printenv LEAN_PATH 2>/dev/null); LEAN_PATH=/root/lc_build:\$LP timeout $T lean /root/lc_build/probe/$s.lean > /root/lc_build/probe/$s.log 2>&1; echo EXIT \$? >> /root/lc_build/probe/$s.log"
scp "${O[@]}" -P $P $H:/root/lc_build/probe/$s.log logs/$s.log >/dev/null || { echo "NO LOG"; exit 3; }
if ! grep -aq "^EXIT" logs/$s.log; then echo "PRIV $s NOT FIRED (no EXIT line)"; exit 3; fi
echo "PRIV $s wall=$(( $(date +%s) - t0 ))s errors=$(grep -ac 'error' logs/$s.log) $(grep -a '^EXIT' logs/$s.log)"
