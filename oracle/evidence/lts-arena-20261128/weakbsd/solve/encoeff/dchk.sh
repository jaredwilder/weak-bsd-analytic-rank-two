#!/bin/bash
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
D=/root/arena/solve/e13kern
O=/root/arena/solve/encoeff
s=$(date +%s)
timeout 900 lake env bash -c "LEAN_PATH=\$LEAN_PATH:$D/olean lean $O/enc_dev.lean" > $O/dev.log 2>&1
echo "RC=$? SECS=$(( $(date +%s) - s ))" >> $O/dev.log
