#!/usr/bin/env bash
# independent recompile of the Farey link on the box; prints LEAN_RESULT
cd /root/claude-solve/fareylink || exit 2
sha256sum E41FareyLink.lean
source /root/work/shared/weakbsd-solve-gpt/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh
cd "$BSD_REPO" || exit 2
s=$(date +%s)
lake env lean /root/claude-solve/fareylink/E41FareyLink.lean > /root/claude-solve/fareylink/verify.out 2>&1
rc=$?
grep -E "chi41_boundary_sum_vanishes|declaration uses" /root/claude-solve/fareylink/verify.out
if [ $rc = 0 ] && ! grep -q "sorryAx\|error\|declaration uses" /root/claude-solve/fareylink/verify.out; then v=CLEAN; else v=OPEN-or-ERROR; fi
echo "LEAN_RESULT E41FareyLink rc=$rc $(( $(date +%s)-s ))s $v"
