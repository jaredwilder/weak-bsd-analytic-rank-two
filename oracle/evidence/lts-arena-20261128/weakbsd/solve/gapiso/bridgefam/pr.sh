#!/bin/bash
# pr.sh NAME... : Mathlib-only compile of /root/claude-solve/bridgefam/NAME.lean with a 24 GB memory cap; time + max RSS.
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
R=/root/claude-solve/bridgefam
for b in "$@"; do
  ( ulimit -v 25000000
    s=$(date +%s)
    timeout 1800 lake env lean $R/$b.lean > $R/$b.log 2>&1
    echo "rc=$? TIME $b $(( $(date +%s)-s ))s (24GB cap)" >> $R/$b.log ) &
done
wait
for b in "$@"; do echo "== $b"; grep -E "TIME|rc=|error" $R/$b.log | head -5; done
