import re,csv,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}

def inert_odd_prime(n):
 p=3
 while p*p<=n:
  if n%p==0:
   v=0
   while n%p==0:n//=p;v+=1
   if p%4==3 and v%2==1:return p
  p+=2
 if n%4==3:return n
 return None
uncompiled=0; modified=0; easy=0; hard=0; cached=0; index=[]
for src in sorted(D.glob('Coeff25000Shard_*.lean')):
 olean=src.with_suffix('.olean')
 if olean.exists() and olean.stat().st_size>0:
  cached+=1; continue
 uncompiled+=1
 s=src.read_text()
 orig=s
 s=s.replace('import E2605FastOneDimAllCoefficients','import E2605FastOneDimAllCoefficients\nimport CMInertZero',1)
 def repl(m):
  global easy,hard
  n=int(m.group(1));v=int(m.group(2))
  p=inert_odd_prime(n)
  if p is None or v!=0:
   hard+=1
   return m.group(0)
  easy+=1
  index.append((n,p))
  return f'theorem coeff_{n} : GPT6FastE2605.fastE2605Coeff1D {n} = (0:ℤ) := by\n  exact GPT6CMInert.fast1D_zero_of_inert_odd_valuation {n} {p}\n    (by decide) (by decide) (by decide) (by decide)'
 pat=r'theorem coeff_(\d+) : GPT6FastE2605\.fastE2605Coeff1D \1 = \((-?\d+):ℤ\) := by decide \+kernel'
 s,count=re.subn(pat,repl,s)
 if s !=orig:
  src.write_text(s);modified+=1
 else:raise AssertionError(src)
print('CACHED_OL_MODULES',cached,'MODIFIED_UNCOMPILED',modified,'FUTURE_FAST_ZERO_CHECKS',easy,'REMAINING_FULL_NONZERO_CHECKS',hard,'INERT_ZERO_P',index[:12])
