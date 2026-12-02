#!/usr/bin/env bash
# copy of gapiso/c41_build2.sh pattern; adds /root/claude-solve/link41/olean; logs into link41 only.
S=/root/work/shared/weakbsd-solve-gpt
source "$S/GPT62_GALOIS_FROB_CLOSE_20261202/ENV.sh"
D=/root/arena/solve/c41
R=/root/claude-solve/link41
LP=/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:/root/arena/solve/close2937/olean:$D/olean:/root/claude-solve/mw41:$S/FULL_BSD_DIAGONAL_HEIGHT_20261202_1922:$S/FULL_BSD_NERON_TATE_NORTHCOTT_20261202_1937:$S/FULL_BSD_DIRECT_GZK_STRIKE_20261202_1855:$S/FULL_BSD_NERON_TATE_20261202_1928:$R/olean
export LP
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
b=$(basename "$1" .lean)
s=$(date +%s)
timeout 1500 lake env bash -c "LEAN_PATH=\$LEAN_PATH:$LP lean $1" > $R/$b.log 2>&1
rc=$?
grep -E -A10 "error" $R/$b.log | head -80
grep -E "depends on axioms|declaration uses" $R/$b.log
if [ $rc = 0 ] && ! grep -q "sorryAx\|error\|declaration uses" $R/$b.log; then v=CLEAN; else v=OPEN-or-ERROR; fi
echo "LEAN_RESULT $b rc=$rc $(( $(date +%s)-s ))s $v"
