"""Exploratory only: no interval or kernel sign certification."""
import math
from pathlib import Path
src=(Path('../Fearless2605Numerics.py')).read_text().split('def calc(N):')[0]
exec(src)
last=None
for i in range(1,401):
    u=12*i/400
    t=math.exp(u)
    f=math.fsum(v*math.exp(-b*t) for b,v in terms if b*t<740)
    s=(f>0)-(f<0)
    if s!=last:
        print("sign",s,"u",u,"t",t,"F",f)
        last=s
