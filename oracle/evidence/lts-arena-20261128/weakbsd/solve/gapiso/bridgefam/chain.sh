#!/bin/bash
# chain.sh P : after E{P}Bridge.olean exists, build Link{P} (olean) and E{P}Final; append a summary to chain_P.out
R=/root/claude-solve/bridgefam
cd $R
while ! grep -q LEAN_RESULT E$1Bridge.log 2>/dev/null; do sleep 20; done
{
grep -h LEAN_RESULT E$1Bridge.log
if grep -q "LEAN_RESULT.*CLEAN" E$1Bridge.log; then
  bash bf.sh Link$1 3600 unlimited
  bash bfinal.sh E$1Final 3600
  grep -A8 ' error' E$1Final.log | head -40
  grep -h "E$1_bridge' depends\|bridge_link' depends\|weakBSD_final' depends" E$1Bridge.log Link$1.log E$1Final.log
fi
sha256sum E$1Bridge.lean Link$1.lean E$1Final.lean
} > chain_$1.out 2>&1
