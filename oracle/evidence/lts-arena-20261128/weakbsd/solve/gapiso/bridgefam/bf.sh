#!/bin/bash
# bf.sh NAME : compile /root/claude-solve/bridgefam/NAME.lean to olean (b41/chk41.sh pattern + link41 olean); log NAME.log
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
R=/root/claude-solve/bridgefam
mkdir -p $R/olean
b=$1
cp $R/$b.lean $R/olean/$b.lean
LP=/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:/root/arena/solve/close2937/olean:/root/arena/solve/b41/olean:/root/claude-solve/link41/olean:$R/olean
ulimit -v ${3:-60000000}
s=$(date +%s)
timeout ${2:-5400} lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP lean --root=$R/olean -o $R/olean/$b.olean $R/olean/$b.lean" > $R/$b.log 2>&1
rc=$?
e=$(date +%s)
if [ $rc != 0 ] || grep -q "error" $R/$b.log; then v="ERROR"
elif grep -q "sorryAx\|declaration uses" $R/$b.log; then v="SORRY"; else v="CLEAN"; fi
echo "LEAN_RESULT $b rc=$rc $((e-s))s $v" | tee -a $R/$b.log
