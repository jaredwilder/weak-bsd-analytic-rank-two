#!/bin/bash
# usage: bash mk.sh NAME -> builds /root/claude-solve/rank0fam/NAME.lean as module NAME into olean/ (log NAME.mk.log)
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/claude-solve/rank0fam
mkdir -p $D/olean
[ -s $D/$1.lean ] || { echo "MK $1 MISSING" > $D/$1.mk.log; exit 3; }
cp $D/$1.lean $D/olean/$1.lean
s=$(date +%s)
timeout 1500 lake env bash -c "LEAN_PATH=\$LEAN_PATH:/root/arena/solve/e13kern/olean:$D/olean lean --root=$D/olean -o $D/olean/$1.olean $D/olean/$1.lean" > $D/$1.mk.log 2>&1
rc=$?
if grep -q "error" $D/$1.mk.log; then v="ERROR"; elif grep -q "sorryAx" $D/$1.mk.log; then v="SORRY"; else v="CLEAN"; fi
echo "MK_RESULT $1 rc=$rc $(( $(date +%s) - s ))s $v" >> $D/$1.mk.log
