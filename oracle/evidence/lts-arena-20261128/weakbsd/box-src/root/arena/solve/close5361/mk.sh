#!/bin/bash
# usage: bash mk.sh NAME -> compile close5361/olean/NAME.lean to olean (log close5361/NAME.log)
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/arena/solve/close5361
s=$(date +%s)
timeout 9000 lake env bash -c "LEAN_PATH=\$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:$D/olean lean --root=$D/olean -o $D/olean/$1.olean $D/olean/$1.lean" > $D/$1.log 2>&1
echo "RC=$? SECS=$(( $(date +%s) - s ))" >> $D/$1.log
