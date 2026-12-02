#!/usr/bin/env python3
"""Read ORIGINAL 617 E2605 cells and generate CHECKABLE Lean ℚ log certificates.
All rational comparisons in this generator are preliminary; each theorem
must be re-proved by Lean norm_num and axiom audited before counting as done.
No generated theorem assumes its result. No external numerical oracle.
"""
import re,sys,time,json
from pathlib import Path
from fractions import Fraction as Q
D=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201')
root=Path('/root/work/shared/weakbsd-solve-gpt')
src=(root/'FearlessGridWitness.lean').read_text()
body=src[src.index('def cells0 :'):src.index('def rows :')]
rows=[tuple(map(int,m)) for m in re.findall(
  r'⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩',body)]
S=10**35
assert len(rows)==617,len(rows)
assert rows[0][0]==S and rows[-1][1]>=200000*S
assert all(a[1]==b[0] for a,b in zip(rows,rows[1:]))
positions=[rows[0][0]]+[v[1] for v in rows]
lower=[0]+[v[4] for v in rows[1:]]+[0]
upper=[0]+[v[5] for v in rows]
assert len(positions)==len(lower)==len(upper)==618
def logsmall(x):
  z=(x-1)/(x+1)
  poly=2*sum((z**(2*i+1)/Q(2*i+1) for i in range(24)),Q(0))
  rem=2*z**49/(Q(49)*(1-z*z))
  return poly,poly+rem
lo2,hi2=logsmall(Q(2))
def logbound(t):
  k=0
  while t>=2:
    t/=2;k+=1
  lo,hi=logsmall(t)
  return k,Q(k)*lo2+lo,Q(k)*hi2+hi
t0=time.monotonic()
records=[]
minLo=minHi=None
for i,(node,l,u) in enumerate(zip(positions,lower,upper)):
  t=Q(node,S)
  k,lo,hi=logbound(t)
  assert Q(2)**k<=t<=Q(2)**(k+1)
  assert Q(l,S)<=lo**3,('BAD LOWER',i)
  assert hi**3<=Q(u,S),('BAD UPPER',i)
  loGap=(lo**3-Q(l,S))*S
  hiGap=(Q(u,S)-hi**3)*S
  minLo=loGap if minLo is None or loGap<minLo else minLo
  minHi=hiGap if minHi is None or hiGap<minHi else minHi
  records.append(dict(i=i,node=node,k=k,l=l,u=u))
print('VALIDATED RATIONAL INPUT RECORDS',len(records),
   'min lower margin fixedpoint units',float(minLo),
   'min upper margin fixedpoint units',float(minHi),
   'seconds',round(time.monotonic()-t0,2),flush=True)
(D/'log_receipts_meta.json').write_text(json.dumps({
 'input_sha':'not computed by Lean',
 'records':len(records),
 'source':'original FearlessGridWitness.cells0..cells30',
 'python_rational_inputs_valid':True,
 'lean_kernel_verified':False,
 'min_lower_gap_fixedpoint_units':str(float(minLo)),
 'min_upper_gap_fixedpoint_units':str(float(minHi))},indent=2))
# Break into independently replayable 8-node source modules.
CHUNK=8
files=[]
for block in range((len(records)+CHUNK-1)//CHUNK):
  rr=records[block*CHUNK:(block+1)*CHUNK]
  name=f'LogReceipt_{block:03}'
  p=D/(name+'.lean')
  code=[
    'import RationalLogCore',
    '/-! Original E2605 617-panel witness: exact rational log cube.',
    f'    Chunk {block}, nodes {rr[0]["i"]} through {rr[-1]["i"]}.',
    '    Every proposition is proved by norm_num over ℚ, NOT assumed.',
    '-/',
    'namespace GPT6WitnessBridge',
    'set_option maxHeartbeats 100000000',
    'set_option maxRecDepth 20000',
    '']
  for r in rr:
    i,node,k,l,u=(r[q] for q in ('i','node','k','l','u'))
    code.extend([
      f'theorem log_receipt_node_{i:03} :',
      f'    ValidLogNode ({node}/{S}:ℚ) {k}',
      f'      {l} {u} FearlessGridWitness.S := by',
      '  norm_num [ValidLogNode, lowerLogQ, upperLogQ,',
      '    logZQ, logPoly24Q, logError24SharpQ,',
      '    FearlessGridWitness.S, Finset.sum_range_succ]',
      ''])
  # audit last theorem per chunk; the result depends on no new axiom.
  for r in rr:
    code.append(f'#print axioms log_receipt_node_{r["i"]:03}')
  code.append('end GPT6WitnessBridge')
  p.write_text('\n'.join(code)+'\n')
  files.append(str(p))
(D/'log_receipts_files.json').write_text(json.dumps(files,indent=2))
print('GENERATED',len(files),'separate Lean source modules in',D,flush=True)
if len(sys.argv)>1 and sys.argv[1]=='pilot':
  print('PILOT_PATH',files[0],flush=True)
