#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
T=$S/GPT6_TRUE_TWIST_GROUP_ISOM_20261202_1804
source "$T/ENV.sh"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$T" && sha256sum -c SHA256SUMS) | tee "$T/SHA256_CHECK.log"
(cd "$S" && sha256sum -c "$T/PEER_SHA256SUMS") | tee "$T/PEER_SHA256_CHECK.log"
mods=(ActualShortCurveScale ScaleSlope ScaleGroup ScaleGroupEquiv ActualK31TwistGroup ActualRationalTwistEmbed ActualK31TwistRank ActualK71PrimeNoComplexParityAssumption CastPointTransport ActualTwistGroupExplicitFormula ActualRationalTwistAnti ActualTwistAntiSubgroup ActualQuadraticRankSumObstruction ActualRankSumTheorem)
for m in "${mods[@]}"; do
  echo "START $m"
  lake env lean --root="$T" -o "$T/$m.olean" "$T/$m.lean" > "$T/$m.replay.log" 2>&1 || { tail -100 "$T/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$T/$m.replay.log"; then tail -100 "$T/$m.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done
python3 - "$T" <<'PY'
import re,sys,pathlib
p=pathlib.Path(sys.argv[1]); mods='ActualShortCurveScale ScaleSlope ScaleGroup ScaleGroupEquiv ActualK31TwistGroup ActualRationalTwistEmbed ActualK31TwistRank ActualK71PrimeNoComplexParityAssumption CastPointTransport ActualTwistGroupExplicitFormula ActualRationalTwistAnti ActualTwistAntiSubgroup ActualQuadraticRankSumObstruction ActualRankSumTheorem'.split()
allowed={'propext','Classical.choice','Quot.sound'}; total=0
for mod in mods:
    source=(p/(mod+'.lean')).read_text(); log=(p/(mod+'.replay.log')).read_text()
    expected=re.findall(r'^#print axioms\s+(\S+)',source,re.M)
    actual=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",log,re.S)
    assert len(expected)==len(actual),(mod,len(expected),len(actual))
    for n,astring in actual:
        axioms=set(x.strip() for x in astring.split(',') if x.strip())
        assert axioms<=allowed,(n,axioms)
        print(n,':',astring.replace('\n',' '))
    assert all(any(name==n or name.endswith('.'+n) for name,_ in actual) for n in expected),mod
    total+=len(actual)
assert total==33,total
print('14_MODULES_33_AXIOM_ENDPOINTS_KERNEL_CLEAN_ACTUAL_BSD_OPEN')
PY
