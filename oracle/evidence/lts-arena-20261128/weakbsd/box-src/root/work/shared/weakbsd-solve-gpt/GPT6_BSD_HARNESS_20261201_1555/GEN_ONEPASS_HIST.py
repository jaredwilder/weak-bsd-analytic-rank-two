#!/usr/bin/env python3
"""Independent pure-integer Gaussian CM histogram candidates for Lean.
All values are UNTRUSTED until one kernel check of the full array
against GPT6CMHistogram.cmHistogramOnePass K.
"""
from pathlib import Path
from math import isqrt
import hashlib,json,sys
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555')
for K in [1000,5000,25000]:
    R=isqrt(K)
    a=[0]*(K+1)
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            n=x*x+y*y
            if n<=K and x%2==1 and y%2==0 and (x+y)%4==1:
                a[n]+=x
    data=','.join(str(v) for v in a)
    code='''import CMOnePassEnumeration
/-! UNTRUSTED guessed FULL CM histogram checked by kernel decide.
One-pass actual Gaussian lattice histogram, no native_decide or IO. -/
namespace GPT6FastHarness
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def expectedCM'''+str(K)+''' : Array ℤ := #[ '''+data+''' ]
theorem onepass_histogram_'''+str(K)+'''_exact :
    GPT6CMHistogram.cmHistogramOnePass '''+str(K)+''' =
       expectedCM'''+str(K)+''' := by decide +kernel
#print axioms onepass_histogram_'''+str(K)+'''_exact
end GPT6FastHarness
'''
    (D/f'OnePassHist{K}.lean').write_text(code)
    print('K',K,'CM checksum',hashlib.sha256(json.dumps(a).encode()).hexdigest(),'bytes',len(code),flush=True)
