import csv,json,pathlib,math
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
csvf='/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'
a={int(r['n']):int(r['an']) for r in csv.DictReader(open(csvf))}
ids=[n for n in range(1,1001) if n%4==1 and n%5!=0 and n%521!=0]
size=16
for z in range((len(ids)+size-1)//size):
 chunk=ids[z*size:(z+1)*size]
 text=['import E2605FastOneDimAllCoefficients',f'/-! Coefficient shard {z}: independent kernel-only proof for {len(chunk)}',
 'actual E2605 LFunction coefficients. Candidate integers from an UNTRUSTED',
 'independent CSV; Lean validates each using its own 1D Gaussian evaluator.',
 'No native_decide, assumed table, or external axiom. -/',
 'namespace GPT6Coeff1000','set_option maxHeartbeats 0','set_option maxRecDepth 20000','']
 for n in chunk:
  v=a.get(n,0)
  text.extend([f'theorem coeff_{n} : GPT6FastE2605.fastE2605Coeff1D {n} = ({v}:ℤ) := by decide +kernel',
      f'theorem elliptic_coeff_{n} : (FearlessSquarefreeAnalytic.W 2605).LFunction {n} = ({v}:ℤ) := by',
      f'  rw [GPT6FastE2605.actual_E2605_coefficient_equals_1D_sqrt_certificate {n} (by decide)]',
      f'  exact coeff_{n}',
      f'#print axioms elliptic_coeff_{n}', ''])
 text.extend(['end GPT6Coeff1000',''])
 (D/f'Coeff1000Shard_{z:03}.lean').write_text('\n'.join(text))
(D/'Coeff1000Manifest.json').write_text(json.dumps({'count':len(ids),'shards':(len(ids)+size-1)//size,'ids':ids,'source':csvf,'purpose':'untrusted suggestions; each coefficient kernel verified'},indent=2))
print('ELIGIBLE_1_TO_1000',len(ids),'SHARDS',(len(ids)+size-1)//size,'NONZERO',sum(a.get(n,0)!=0 for n in ids))
