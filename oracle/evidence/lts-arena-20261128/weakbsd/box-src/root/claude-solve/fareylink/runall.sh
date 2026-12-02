#!/usr/bin/env bash
# compile E41FareyLink + six family files in parallel; one LEAN_RESULT per file
cd /root/claude-solve/fareylink || exit 2
source /root/work/shared/weakbsd-solve-gpt/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh
cd "$BSD_REPO" || exit 2
one() {
  f=$1; s=$(date +%s)
  timeout 3000 lake env lean /root/claude-solve/fareylink/$f.lean > /root/claude-solve/fareylink/$f.out 2>&1
  rc=$?
  if [ $rc = 0 ] && ! grep -q "sorryAx\|error\|declaration uses" /root/claude-solve/fareylink/$f.out; then v=CLEAN; else v=OPEN-or-ERROR; fi
  echo "LEAN_RESULT $f rc=$rc $(( $(date +%s)-s ))s $v $(sha256sum /root/claude-solve/fareylink/$f.lean | cut -c1-64)"
  grep "boundary_sum_vanishes' depends" /root/claude-solve/fareylink/$f.out
}
for f in E41FareyLink EFareyLink_137 EFareyLink_257 EFareyLink_313 EFareyLink_353 EFareyLink_457 EFareyLink_761; do
  one $f > /root/claude-solve/fareylink/$f.result &
done
wait
cat /root/claude-solve/fareylink/*.result
