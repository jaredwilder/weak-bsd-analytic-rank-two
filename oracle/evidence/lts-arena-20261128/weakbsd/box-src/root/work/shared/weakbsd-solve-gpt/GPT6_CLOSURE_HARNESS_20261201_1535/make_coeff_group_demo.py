import json,csv,pathlib,re
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
ids=[]
for i in [0,1]:
 src=(D/f'Coeff1000Shard_{i:03}.lean').read_text()
 ids += [int(x) for x in re.findall(r'^theorem coeff_(\d+) :',src,re.M)]
s=['import Coeff1000Shard_000','import Coeff1000Shard_001','import FinitePolynomialListBridge',
'/-! Compare a finite LIST of 32 true kernel-checked original coefficients',
'against an untrusted integer witness without redoing the expensive',
'one-dimensional Gaussian arithmetic (all coeff lemmas are imported). -/',
'namespace GPT6CoeffTable','set_option maxHeartbeats 10000000',
'def demoIndices : List ℕ := ['+','.join(map(str,ids))+']',
'def demoPairs : List (ℕ × ℤ) := ['+','.join(f'({n},{a.get(n,0)})' for n in ids)+']',
'','theorem demoPairs_exact :',
'   (demoIndices.map (fun n => (n,GPT6FastE2605.fastE2605Coeff1D n))) = demoPairs := by',
'  simp only [demoIndices, demoPairs, List.map_cons, List.map_nil,']
for i,n in enumerate(ids):s.append('    GPT6Coeff1000.coeff_'+str(n)+(',' if i<len(ids)-1 else ']'))
s.extend(['#print axioms demoPairs_exact','end GPT6CoeffTable',''])
(D/'CoefficientListGroupDemo.lean').write_text('\n'.join(s))
print('GENERATED',len(ids),'true-verified integer coefficient source entries')
