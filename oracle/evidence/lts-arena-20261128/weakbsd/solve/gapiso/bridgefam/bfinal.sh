#!/usr/bin/env bash
# bfinal.sh NAME : compile /root/claude-solve/bridgefam/NAME.lean (c41/build4.sh pattern) with bridgefam/olean + rankfam.
S=/root/work/shared/weakbsd-solve-gpt
source "$S/GPT62_GALOIS_FROB_CLOSE_20261202/ENV.sh"
R=/root/claude-solve/bridgefam
LP=$R/olean:/root/claude-solve/rankfam:/root/claude-solve/link41/olean:/root/claude-solve/fareylink/olean:$S:/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:/root/arena/solve/close2937/olean:/root/arena/solve/b41/olean:/root/arena/solve/c41/olean:$S/FULL_BSD_DIAGONAL_HEIGHT_20261202_1922:$S/FULL_BSD_NERON_TATE_NORTHCOTT_20261202_1937:$S/FULL_BSD_DIRECT_GZK_STRIKE_20261202_1855:$S/FULL_BSD_NERON_TATE_20261202_1928
export LP
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
b=$(basename "$1" .lean)
s=$(date +%s)
timeout ${2:-3600} lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP lean $R/$b.lean" > $R/$b.log 2>&1
rc=$?
if [ $rc = 0 ] && ! grep -q "sorryAx\|error\|declaration uses" $R/$b.log; then v=CLEAN; else v=OPEN-or-ERROR; fi
echo "LEAN_RESULT $b rc=$rc $(( $(date +%s)-s ))s $v" | tee -a $R/$b.log
