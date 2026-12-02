#!/usr/bin/env python3
from pathlib import Path
from fractions import Fraction as Q
import ast,json,hashlib
from FearlessScaleExperiment import coeffs
d=Path(__file__).parent
db=d/"FearlessCremona00000-09999.txt"
assert hashlib.sha256(db.read_bytes()).hexdigest()=="259f3846329395b371e8079c77a6f1097adaebc98a054974573e241416efa968"
row=next(line.split() for line in db.read_text().splitlines() if line.startswith("9647 c 1 "))
N=int(row[0]);a=tuple(ast.literal_eval(row[3]));c,eps=coeffs(N,a,64)
assert eps==1
for q in (Q(3,4),Q(4,5)):
    f=Q(0)
    for n in range(64,0,-1):f=(f+Q(c[n],n))*q
    tail=6*65**2*q**65
    assert abs(f)>tail
    print(json.dumps({"q":str(q),"prefix":str(f),"tail_bound":str(tail),"prefix_decimal":float(f),"tail_decimal":float(tail),"sign":1 if f>0 else -1}))
# Fricke q0 > 4/5: sqrt(9647)>98, pi<22/7, x=2*pi/sqrt(9647)<44/(7*98).
# exp(-x) >= 1-x > 4/5; so both q are on the intended half line.
assert 98**2<N and 1-Q(44,7*98)>Q(4,5)
print("FRICKE_BOUND_PASS", "root_sign",eps,"reference_rank",row[4])
