S=wilder-bsd-rank2-twisted-height-identity; C=oracle/evidence/msl-machine/campaigns/wilder-$S; O=$C/obligations
for id in wilder-bsd-r2-E41-2torsion wilder-bsd-r2-E41-descent wilder-bsd-r2-omega-ratio-sq wilder-bsd-r2-twist-D-fund; do python oracle/tools/wilder/wilder.py kernel --slug $S --spec $O/$id.json --sync >> $C/batch12.log 2>&1; done
k=0
for r in 12 13 14 15 16 17 18 19 20; do
  python oracle/dmsl/marriage.py step --target "wilder:$S"
  out=$(python oracle/tools/wilder/wilder.py round --slug $S --file $C/r$r.msl 2>&1); echo "$out"
  if echo "$out" | grep -q "REFUSED (marriage)"; then python oracle/msl_d/steer_forge.py absorb $C/steer.json; out=$(python oracle/tools/wilder/wilder.py round --slug $S --file $C/r$r.msl 2>&1); echo "$out"; fi
  if echo "$out" | grep -q "KERNEL ROUND"; then k=$((k+1)); python oracle/tools/wilder/wilder.py kernel --slug $S --spec $O/wilder-bsd-r2-E34-cond.json --sync; fi
  if echo "$out" | grep -q "REFUSED: KERNEL"; then python oracle/tools/wilder/wilder.py kernel --slug $S --spec $O/wilder-bsd-r2-E41-cond.json --sync; python oracle/dmsl/marriage.py step --target "wilder:$S"; python oracle/msl_d/steer_forge.py absorb $C/steer.json; python oracle/tools/wilder/wilder.py round --slug $S --file $C/r$r.msl; fi
  if echo "$out" | grep -q "^STOP"; then break; fi
done
