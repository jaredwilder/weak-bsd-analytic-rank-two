#!/usr/bin/env bash
# fireB.sh <local .lean> : Mathlib-only compile into /root/claude-solve/link41 (+ olean), prints LEAN_RESULT.
B="C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/box.sh"
n=$(basename "$1" .lean)
R=/root/claude-solve/link41
bash "$B" put "$1" "$R/$n.lean" >/dev/null
bash "$B" run "mkdir -p $R/olean; cd /root/arena/slots/fable-bsd/.oma/formal-conjectures && s=\$(date +%s); timeout 1500 lake env lean --root=$R -o $R/olean/$n.olean $R/$n.lean > $R/$n.out 2>&1; e=\$?; echo EXIT=\$e SECS=\$((\$(date +%s)-s)); grep -A12 'error' $R/$n.out | head -${2:-80}; grep -E 'depends on axioms|declaration uses' $R/$n.out; if [ \$e = 0 ] && ! grep -q 'sorryAx\|error\|declaration uses' $R/$n.out; then echo LEAN_RESULT: CLEAN; else echo LEAN_RESULT: OPEN-or-ERROR; fi"
