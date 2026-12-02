#!/bin/bash
# HNCore -> (HN53 || HN61) -> check close5361.lean. Run under nohup; poll build.out.
D=/root/arena/solve/close5361
mkdir -p $D/olean
cp /root/arena/solve/close2937/olean/FamHB.olean /root/arena/solve/close2937/olean/FamHB.ilean $D/olean/ 2>/dev/null
cp $D/HNCore.lean $D/HN53.lean $D/HN61.lean $D/olean/
bash $D/mk.sh HNCore; tail -n 1 $D/HNCore.log
bash $D/mk.sh HN53 & bash $D/mk.sh HN61 & wait
tail -n 1 $D/HN53.log $D/HN61.log
grep -h "depends on axioms\|error" $D/HN53.log $D/HN61.log | head -20
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
s=$(date +%s)
timeout 9000 lake env bash -c "LEAN_PATH=\$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:$D/olean lean $D/close5361.lean" > $D/close5361.log 2>&1
rc=$?
if grep -q "error" $D/close5361.log; then v="ERROR: $(grep -m1 'error' $D/close5361.log | cut -c1-200)"
elif grep -q "sorryAx" $D/close5361.log; then v="SORRY"; else v="CLEAN"; fi
echo "LEAN_RESULT close5361 rc=$rc $(( $(date +%s) - s ))s $v" | tee -a $D/close5361.log
echo BUILD_DONE
