#!/usr/bin/env python3
"""Finite EXACT Tunnell forms for odd squarefree n=80755=31*5*521.
Convention:
 A(n)=#{(x,y,z)in Z^3:2x²+y²+8z²=n}
 B(n)=#{(x,y,z)in Z^3:2x²+y²+32z²=n}
Classical Tunnell-Waldspurger gives analytic L(E_n,1) ∝ (A-2B)^2,
up to normalization; the general theorem is NOT proved in pinned Lean.
These integer counts are exploratory until a Lean kernel certificate.
"""
from math import isqrt
import json,hashlib
from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905')
def cnt(n,c):
    total=0;byz=[];examples=[]
    for z in range(-isqrt(n//c),isqrt(n//c)+1):
        m=n-c*z*z
        row=0
        for x in range(-isqrt(m//2),isqrt(m//2)+1):
            t=m-2*x*x
            y=isqrt(t)
            if y*y==t:
                row+=1 if y==0 else 2
                if len(examples)<10:examples.append((x,y,z))
        byz.append((z,row));total+=row
    return total,byz,examples
for n in (1,5,7,13,31,80755):
    a,az,ae=cnt(n,8)
    b,bz,be=cnt(n,32)
    print('n',n,'A',a,'B',b,'A-2B',a-2*b,'2A-B',2*a-b,flush=True)
    if n==80755:
        payload={'n':n,'squarefree_factors':[5,31,521],'A':a,'B':b,'A_minus_2B':a-2*b,'twice_A_minus_B':2*a-b,'by_z_A':az,'by_z_B':bz,'sample_A':ae,'sample_B':be,'status':'UNTRUSTED numerical exact-integer candidate. Lean must verify counts. Tunnell formula not formalized.'}
        p=D/'TUNNELL_80755_CANDIDATE.json'
        p.write_text(json.dumps(payload,separators=(',',':'))+'\n')
        print('SHA256',hashlib.sha256(p.read_bytes()).hexdigest())
