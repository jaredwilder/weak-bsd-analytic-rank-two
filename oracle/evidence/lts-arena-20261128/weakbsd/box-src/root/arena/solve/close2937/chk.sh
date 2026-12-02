#!/bin/bash
# usage: bash chk.sh FILE.lean -> check against e13kern + headn + close2937 oleans
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/arena/solve/close2937
b=$(basename "$1" .lean)
s=$(date +%s)
timeout 1500 lake env bash -c "LEAN_PATH=\$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:$D/olean lean $1" > $D/$b.log 2>&1
rc=$?
if grep -q "error" $D/$b.log; then v="ERROR: $(grep -m1 'error' $D/$b.log | cut -c1-200)"
elif grep -q "sorryAx" $D/$b.log; then v="SORRY"; else v="CLEAN"; fi
echo "LEAN_RESULT $b rc=$rc $(( $(date +%s) - s ))s $v" | tee -a $D/$b.log
