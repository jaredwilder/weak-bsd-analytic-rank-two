import re,csv,pathlib,math
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}

def odd_inert_factor(n):
 orig=n;p=3
 while p*p<=n:
  if n%p==0:
   v=0
   while n%p==0:n//=p;v+=1
   if p%4==3 and v%2==1:
    m=orig//(p**v)
    assert math.gcd(p**v,m)==1 and (2*((v-1)//2)+1)==v
    return p,(v-1)//2,m
  p+=2
 if n%4==3:return n,0,1
 return None

count=0; modified=0
for f in sorted(D.glob('Coeff25000Shard_*.lean')):
 if f.with_suffix('.olean').exists():continue
 s=f.read_text()
 # Only rewrite the existing expensive Nat.factorization-style inert theorem.
 pat=r'theorem coeff_(\d+) : GPT6FastE2605\.fastE2605Coeff1D \1 = \(0:ℤ\) := by\n  exact GPT6CMInert\.fast1D_zero_of_inert_odd_valuation \1 (\d+)\n    \(by decide\) \(by decide\) \(by decide\) \(by decide\)'
 def sub(m):
  global count
  n=int(m.group(1));p0=int(m.group(2))
  assert a.get(n,0)==0
  fac=odd_inert_factor(n);assert fac is not None,(n,p0)
  p,j,left=fac
  assert p==p0,(n,p,p0)
  count+=1
  return f'''theorem coeff_{n} : GPT6FastE2605.fastE2605Coeff1D {n} = (0:ℤ) := by
  have h := GPT6CMInert.fast1D_zero_inert_factor {p} {j} {left}
    (by decide) (by decide) (by decide)
  change GPT6FastE2605.fastE2605Coeff1D {n} = 0 at h
  exact h'''
 s2,num=re.subn(pat,sub,s)
 if num:
  s2=s2.replace('import CMInertZero','import CMInertFactorZero')
  f.write_text(s2);modified+=1
print('REWRITTEN_INERT_FACTOR_EXPLICIT',count,'MODULES',modified,'FUTURE_SHARDS_STILL_TO_COMPILE',len([f for f in D.glob('Coeff25000Shard_*.lean') if not f.with_suffix('.olean').exists()]))
