#!/bin/bash
# usage: bash mk.sh NAME  -> compiles e13kern/olean/NAME.lean to NAME.olean (logs to e13kern/NAME.log)
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/arena/solve/e13kern
s=$(date +%s)
timeout 1500 lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D/olean lean --root=$D/olean -o $D/olean/$1.olean $D/olean/$1.lean" > $D/$1.log 2>&1
echo "RC=$? SECS=$(( $(date +%s) - s ))" >> $D/$1.log
