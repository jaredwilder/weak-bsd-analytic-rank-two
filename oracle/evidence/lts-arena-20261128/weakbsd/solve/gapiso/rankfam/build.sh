#!/usr/bin/env bash
# build rankfam modules as oleans (same env as mw41/build.sh); prints LEAN_RESULT per module
S=/root/work/shared/weakbsd-solve-gpt
source "$S/GPT62_GALOIS_FROB_CLOSE_20261202/ENV.sh"
Z=/root/claude-solve/rankfam
export Z
export LEAN_PATH="$Z:$S/FULL_BSD_DIAGONAL_HEIGHT_20261202_1922:$S/FULL_BSD_NERON_TATE_NORTHCOTT_20261202_1937:$S/FULL_BSD_DIRECT_GZK_STRIKE_20261202_1855:$S/FULL_BSD_NERON_TATE_20261202_1928:$LEAN_PATH"
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures || exit 2
for m in "$@"; do
  s=$(date +%s)
  timeout 3000 lake env bash -c "export LEAN_PATH=\"$Z:\$LEAN_PATH\"; lean --root=$Z -o $Z/$m.olean $Z/$m.lean" > "$Z/$m.log" 2>&1
  rc=$?
  grep -E "error|depends on axioms|declaration uses" "$Z/$m.log" | head -12
  if [ $rc = 0 ] && ! grep -q "sorryAx\|error\|declaration uses" "$Z/$m.log"; then v=CLEAN; else v=OPEN-or-ERROR; fi
  echo "LEAN_RESULT $m rc=$rc $(( $(date +%s)-s ))s $v"
done
