#!/usr/bin/env bash
# fire.sh <local .lean> [lines] : put on the arena box, compile against the pinned FormalConjectures
# (/root/arena/slots/fable-bsd/.oma/formal-conjectures, commit 9097e2f9), print LEAN_RESULT.
B="C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/box.sh"
n=$(basename "$1")
bash "$B" put "$1" "/root/claude-solve/$n" >/dev/null
bash "$B" run "cd /root/arena/slots/fable-bsd/.oma/formal-conjectures && s=\$(date +%s); timeout 500 lake env lean /root/claude-solve/$n > /root/claude-solve/$n.out 2>&1; e=\$?; echo EXIT=\$e SECS=\$((\$(date +%s)-s)); grep -A12 'error' /root/claude-solve/$n.out | head -${2:-60}; grep -E 'depends on axioms|declaration uses' /root/claude-solve/$n.out; if [ \$e = 0 ] && ! grep -q 'sorryAx\|error\|declaration uses' /root/claude-solve/$n.out; then echo LEAN_RESULT: CLEAN; else echo LEAN_RESULT: OPEN-or-ERROR; fi"
