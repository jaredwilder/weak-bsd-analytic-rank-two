import math,pathlib
D=pathlib.Path('/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535')
def make(K):
 m=math.isqrt(K);a=[0]*(K+1)
 for x in range(-m,m+1):
  if x%2!=1:continue
  for y in range(-m,m+1):
   if y%2==0 and (x+y)%4==1:
    n=x*x+y*y
    if n<=K:a[n]+=x
 return a
K=1000;a=make(K)
assert a[1]==1 and a[9]==-3 and a[13]==6 and a[17]==2
code=['import CMOnePassEnumeration', '/-! A WHOLE-ARRAY kernel proof of all 1001 bounded CM norm-form',
'coefficients by single-pass enumeration. The expected array is from an',
'UNTRUSTED Python integer generator, with every entry validated by Lean.',
'All 1001 entries are checked simultaneously; no native_decide. -/',
'namespace GPT6CMHistogram',
'set_option maxHeartbeats 0','set_option maxRecDepth 20000',
'def expected1000 : Array ℤ := #[ '+', '.join(map(str,a))+' ]',
'theorem whole_histogram_1000 : cmHistogramOnePass 1000 = expected1000 := by decide +kernel',
'#print axioms whole_histogram_1000','end GPT6CMHistogram']
(D/'CMHistogram1000.lean').write_text('\n'.join(code)+'\n')
print('GENERATED',K,'values',len(a),'nonzero',sum(bool(x) for x in a),'bytes',(D/'CMHistogram1000.lean').stat().st_size)
