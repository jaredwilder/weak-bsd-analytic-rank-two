import csv,json,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
ids=[n for n in range(1001,5001) if n%4==1 and n%5!=0 and n%521!=0]
size=20
for z in range((len(ids)+size-1)//size):
 c=ids[z*size:(z+1)*size]
 text=['import E2605FastOneDimAllCoefficients',f'/-! E2605 actual coefficient batch 1001..5000; shard {z:03}.',
 'All suggested integer values from independent untrusted CSV; each',
 'is VERIFIED by Lean kernel reduction of the 1D Gaussian evaluator.',
 'NO native_decide, no external proof assumptions. -/',
 'namespace GPT6Coeff5000','set_option maxHeartbeats 0','set_option maxRecDepth 20000','']
 for n in c:
  v=a.get(n,0)
  text.extend([f'theorem coeff_{n} : GPT6FastE2605.fastE2605Coeff1D {n} = ({v}:ℤ) := by decide +kernel',
      f'theorem elliptic_coeff_{n} : (FearlessSquarefreeAnalytic.W 2605).LFunction {n} = ({v}:ℤ) := by',
      f'  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate {n} (by decide)]',
      f'  exact coeff_{n}',
      f'#print axioms elliptic_coeff_{n}',''])
 text.extend(['end GPT6Coeff5000',''])
 (D/f'Coeff5000Shard_{z:03}.lean').write_text('\n'.join(text))
(D/'Coeff5000Manifest.json').write_text(json.dumps({'count':len(ids),'shards':(len(ids)+size-1)//size,'ids':ids,'source':'independent untrusted coefficient CSV'},indent=2))
print('ELIGIBLE_1001_TO_5000',len(ids),'SHARDS',(len(ids)+size-1)//size,'NONZERO',sum(a.get(n,0)!=0 for n in ids))
