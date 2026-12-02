#!/usr/bin/env bash
# verify2.sh <file.lean> ... : independent recompile of Farey-link files on the box; LEAN_RESULT per file
source /root/work/shared/weakbsd-solve-gpt/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh
for f in "$@"; do
  p=/root/claude-solve/fareylink/$f
  sha256sum "$p" | cut -c1-16
  grep -c sorry "$p"
  s=$(date +%s)
  (cd "$BSD_REPO" && lake env lean "$p") > "$p.verify" 2>&1
  rc=$?
  grep -E "boundary_sum_vanishes' depends" "$p.verify"
  if [ $rc = 0 ] && ! grep -q "sorryAx\|error\|declaration uses" "$p.verify"; then v=CLEAN; else v=OPEN-or-ERROR; fi
  echo "LEAN_RESULT $f rc=$rc $(( $(date +%s)-s ))s $v"
done
