#!/usr/bin/env python3
"""Independent reference cross-check against the displayed LMFDB q-expansion,
https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/990/2/a/e/ (terms 1–64)."""
from Fearless990b1 import coefficients
ref={1:1,2:-1,4:1,5:1,7:-4,8:-1,10:-1,11:-1,13:-4,14:4,16:1,17:6,19:2,20:1,22:1,23:6,25:1,26:4,28:-4,29:6,31:8,32:-1,34:-6,35:-4,37:2,38:-2,40:-1,41:6,43:-10,44:-1,46:-6,47:6,49:9,50:-1,52:-4,53:-6,55:-1,56:4,58:-6,61:8,62:-8,64:1}
a=coefficients(990,(1,-1,0,-10734,430740),64)
bad=[(n,a[n],ref.get(n,0)) for n in range(1,65) if a[n]!=ref.get(n,0)]
print("REFERENCE_PREFIX_MATCH",64-len(bad),"/ 64", "mismatches",bad)
assert not bad
