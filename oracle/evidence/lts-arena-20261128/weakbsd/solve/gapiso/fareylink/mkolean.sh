#!/usr/bin/env bash
# compile E41FareyLink to an olean usable from the c41 build (same formal-conjectures repo)
source /root/work/shared/weakbsd-solve-gpt/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh
F=$(find /root/work/shared/weakbsd-solve-gpt -name 'ClaudeE34FareyChecks.olean' | head -1)
echo "ClaudeE34FareyChecks olean: $F"
O=/root/claude-solve/fareylink/olean
mkdir -p "$O"
cp /root/claude-solve/fareylink/E41FareyLink.lean "$O/E41FareyLink.lean"
cd "$BSD_REPO" || exit 2
s=$(date +%s)
lake env lean --root="$O" -o "$O/E41FareyLink.olean" "$O/E41FareyLink.lean" > "$O/build.log" 2>&1
rc=$?
grep -E "error|boundary_sum_vanishes' depends" "$O/build.log" | head -5
echo "OLEAN rc=$rc $(( $(date +%s)-s ))s dir_of_checks=$(dirname "$F")"
ls -la "$O"/*.olean
