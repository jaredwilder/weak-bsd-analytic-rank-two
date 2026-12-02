#!/bin/bash
# usage: bash chk.sh NAME  -> checks /root/claude-solve/rank0fam/NAME.lean (may import E13Base) into NAME.log
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/claude-solve/rank0fam
[ -s $D/$1.lean ] || { echo "LEAN_RESULT $1 MISSING" > $D/$1.log; exit 3; }
s=$(date +%s)
timeout 1500 lake env bash -c "LEAN_PATH=\$LEAN_PATH:/root/arena/solve/e13kern/olean:$D/olean lean $D/$1.lean" > $D/$1.log 2>&1
rc=$?
e=$(date +%s)
if grep -q "error" $D/$1.log; then v="ERROR"; elif grep -q "sorryAx" $D/$1.log; then v="SORRY"; else v="CLEAN"; fi
echo "LEAN_RESULT $1 rc=$rc $((e-s))s $v" >> $D/$1.log
