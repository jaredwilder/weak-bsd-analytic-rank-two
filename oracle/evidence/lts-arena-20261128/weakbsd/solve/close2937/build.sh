#!/bin/bash
D=/root/arena/solve/close2937
mkdir -p $D/olean
cp /root/arena/solve/famhb/hb_r3.lean $D/olean/FamHB.lean
{ echo 'import EnT'; cat /root/arena/solve/headn/headn_part.lean; } > $D/olean/HN.lean
bash $D/mk.sh FamHB & bash $D/mk.sh HN & wait
tail -n 1 $D/FamHB.log $D/HN.log
bash $D/chk.sh $D/close2937.lean
