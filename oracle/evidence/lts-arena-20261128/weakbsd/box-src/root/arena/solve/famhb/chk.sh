#!/bin/bash
# usage: bash chk.sh FILE.lean -> checks a file that may import olean modules from e13kern/olean
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/arena/solve/famhb; O=/root/arena/solve/e13kern/olean
b=$(basename "$1" .lean)
s=$(date +%s)
timeout 900 lake env bash -c "LEAN_PATH=\$LEAN_PATH:$O lean $1" > $D/$b.log 2>&1
rc=$?
e=$(date +%s)
if grep -q "error" $D/$b.log; then v="ERROR: $(grep -m1 'error' $D/$b.log | cut -c1-200)"
elif grep -q "sorryAx" $D/$b.log; then v="SORRY"; else v="CLEAN"; fi
echo "LEAN_RESULT $b rc=$rc $((e-s))s $v" | tee -a $D/$b.log
