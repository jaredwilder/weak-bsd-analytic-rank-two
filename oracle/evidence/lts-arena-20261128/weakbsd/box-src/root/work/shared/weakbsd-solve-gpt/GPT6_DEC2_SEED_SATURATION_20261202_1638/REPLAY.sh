#!/usr/bin/env bash
set -eo pipefail
T=/root/work/shared/weakbsd-solve-gpt/GPT6_DEC2_SEED_SATURATION_20261202_1638
source "$T/ENV.sh"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$T"; sha256sum -c SHA256SUMS) | tee "$T/SHA256_CHECK.log"
(cd "$S"; sha256sum -c "$T/PEER_SHA256SUMS") | tee "$T/PEER_SHA256_CHECK.log"
mods=(SeedSaturation ActualK31Seed ActualK31NoThreeTorsion ActualK31SeedTest FixedPrimeRankThree DegreeOnePrimeBound DegreeOneSixFrobenius)
for m in "${mods[@]}"; do
 echo "START $m"
 lake env lean --root="$T" -o "$T/$m.olean" "$T/$m.lean" > "$T/$m.replay.log" 2>&1 || { tail -60 "$T/$m.replay.log"; exit 1; }
 if grep -Eq 'sorryAx|error:' "$T/$m.replay.log"; then tail -60 "$T/$m.replay.log"; exit 1; fi
 echo "KERNEL_CLEAN $m"
done
python3 - "$T" <<'PY'
import re,sys,pathlib
p=pathlib.Path(sys.argv[1])
names=['SeedSaturation','ActualK31Seed','ActualK31NoThreeTorsion','ActualK31SeedTest','FixedPrimeRankThree','DegreeOnePrimeBound','DegreeOneSixFrobenius']
allow={'propext','Classical.choice','Quot.sound'}
total=0
for m in names:
 expected=re.findall(r'^#print axioms\s+(\S+)',(p/(m+'.lean')).read_text(),re.M)
 actual=re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",(p/(m+'.replay.log')).read_text(),re.S)
 assert len(expected)==len(actual),(m,expected,actual)
 for n,a in actual:
  assert set(x.strip() for x in a.split(',') if x.strip())<=allow,(n,a)
  print(n,':',a.replace('\n',' '))
 assert all(any(n==x or n.endswith('.'+x) for n,_ in actual) for x in expected)
 total+=len(actual)
assert total==29,total
print('7_MODULES_29_ENDPOINTS_ALL_KERNEL_CLEAN; BSD_OPEN')
PY
