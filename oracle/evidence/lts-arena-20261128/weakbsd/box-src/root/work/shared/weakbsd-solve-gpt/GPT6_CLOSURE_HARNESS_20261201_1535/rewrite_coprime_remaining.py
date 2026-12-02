import re,csv,pathlib,math
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}
idx={}
for f in sorted(list(D.glob('Coeff1000Shard_*.lean'))+list(D.glob('Coeff5000Shard_*.lean'))):
 assert f.with_suffix('.olean').exists(),f
 for n in re.findall(r'^theorem coeff_(\d+) :',f.read_text(),re.M):
  idx[int(n)]=(f.stem,('GPT6Coeff1000' if '1000' in f.stem else 'GPT6Coeff5000'))
mods=0
count=0
for f in sorted(D.glob('Coeff25000Shard_*.lean')):
 if f.with_suffix('.olean').exists():continue
 s=f.read_text()
 required=set()
 def repl(m):
  global count
  n=int(m.group(1));v=int(m.group(2))
  if a.get(n,0)!=v or v==0:return m.group(0)
  choice=None
  for k in range(2,math.isqrt(n)+1):
   if n%k==0 and math.gcd(k,n//k)==1 and k in idx and (n//k) in idx:
    choice=(k,n//k);break
  if choice is None:return m.group(0)
  k,j=choice
  assert a.get(k,0)*a.get(j,0)==v,(n,k,j,a.get(k),a.get(j),v)
  modk,nsk=idx[k];modj,nsj=idx[j]
  required.update([modk,modj])
  count+=1
  return f'''theorem coeff_{n} : GPT6FastE2605.fastE2605Coeff1D {n} = ({v}:ℤ) := by
  have h := GPT6CMInert.fast1D_mul_of_coprime {k} {j}
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D {n} =
    GPT6FastE2605.fastE2605Coeff1D {k} *
    GPT6FastE2605.fastE2605Coeff1D {j} at h
  rw [h, {nsk}.coeff_{k}, {nsj}.coeff_{j}]
  norm_num'''
 pat=r'theorem coeff_(\d+) : GPT6FastE2605\.fastE2605Coeff1D \1 = \((-?\d+):ℤ\) := by decide \+kernel'
 ss,nchanges=re.subn(pat,repl,s)
 if nchanges:
  oldImports='import E2605FastOneDimAllCoefficients\nimport CMInertZero'
  if oldImports not in ss:raise AssertionError((f,'unexpected import'))
  ss=ss.replace(oldImports,oldImports+'\nimport E2605FastMul'+''.join('\nimport '+z for z in sorted(required)),1)
  if ss!=s:f.write_text(ss);mods+=1
print('COPRIME_REWRITTEN',count,'MODULES_UPDATED',mods,'NOTE actual original Coeff25000Shard theorem proof names unchanged')
