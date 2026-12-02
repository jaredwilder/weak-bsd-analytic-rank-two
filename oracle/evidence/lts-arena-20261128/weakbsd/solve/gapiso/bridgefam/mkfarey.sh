#!/usr/bin/env bash
# mkfarey.sh P : olean for /root/claude-solve/fareylink/EFareyLink_P.lean into /root/claude-solve/bridgefam/olean
# (copy of fareylink/mkolean.sh pattern; reads fareylink, writes only bridgefam/olean).
source /root/work/shared/weakbsd-solve-gpt/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh
O=/root/claude-solve/bridgefam/olean
mkdir -p "$O"
cp /root/claude-solve/fareylink/EFareyLink_$1.lean "$O/EFareyLink_$1.lean"
cd "$BSD_REPO" || exit 2
s=$(date +%s)
lake env lean --root="$O" -o "$O/EFareyLink_$1.olean" "$O/EFareyLink_$1.lean" > "$O/EFareyLink_$1.build.log" 2>&1
rc=$?
grep -E "error|boundary_sum_vanishes' depends" "$O/EFareyLink_$1.build.log" | head -5
echo "OLEAN EFareyLink_$1 rc=$rc $(( $(date +%s)-s ))s"
