#!/bin/bash
# usage: bash chk41.sh FILE.lean [olean] -> compile against FamHB (close2937/olean) + e13kern oleans; log in /root/arena/solve/a41
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/arena/solve/c41
mkdir -p $D/olean
b=$(basename "$1" .lean)
LP=/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:/root/arena/solve/close2937/olean:$D/olean
s=$(date +%s)
if [ "$2" = "olean" ]; then
  timeout 1500 lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP lean --root=$D/olean -o $D/olean/$b.olean $D/olean/$b.lean" > $D/$b.log 2>&1
else
  timeout 1500 lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP lean $1" > $D/$b.log 2>&1
fi
rc=$?
e=$(date +%s)
if grep -q "error" $D/$b.log; then v="ERROR"
elif grep -q "sorryAx" $D/$b.log; then v="SORRY"; else v="CLEAN"; fi
echo "LEAN_RESULT $b rc=$rc $((e-s))s $v" | tee -a $D/$b.log
