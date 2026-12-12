from fractions import Fraction as F
import math,json
from pathlib import Path
K=300
A=[0]*(K+1)
for x in range(-math.isqrt(K),math.isqrt(K)+1):
 for y in range(-math.isqrt(K),math.isqrt(K)+1):
  n=x*x+y*y
  if 0<n<=K and x%2==1 and y%2==0 and (x+y)%4==1:
   chi=0 if math.gcd(n,136)>1 else (1 if n%8 in (1,7) else -1)*(1 if pow(n%17,8,17)==1 else -1)
   A[n]+=x*chi
nodes=list(range(1,11))+list(range(15,51,5))+list(range(75,151,25))
def floor(x,s): return F((x*s).__floor__(),s)
def ceil(x,s): return F((x*s).__ceil__(),s)
def r(x): return f'({x.numerator}/{x.denominator})' if x.denominator!=1 else f'({x.numerator})'
def logpart(t):
 z=(t-1)/(t+1)
 lo=2*sum(z**(2*i+1)/F(2*i+1) for i in range(24))
 return lo,lo+2*z**49/(49*(1-z*z))
def logbound(t):
 k=t.bit_length()-1
 a,b=logpart(F(2)); c,d=logpart(F(t,2**k))
 return k,floor(k*a+c,100),ceil(k*b+d,100)
def qb(t): return floor(F(954850,1000000)**t,100000),ceil(F(954852,1000000)**t,100000)
def tail(x):
 n=K+1
 return x**n*(n*n/(1-x)+2*n*x/(1-x)**2+x*(1+x)/(1-x)**3)
def bounds(l,u):
 rlo,_=qb(u); _,rhi=qb(l)
 m=floor(sum(v*(rlo if v>0 else rhi)**n for n,v in enumerate(A) if v)-tail(rhi),100)
 _,wlo,_=logbound(l); _,_,whi=logbound(u)
 d=floor((u-l)*m*(wlo if m>=0 else whi)**2,100)
 return rlo,rhi,m,wlo,whi,d
for j,t in enumerate(nodes):
 lo,hi=qb(t);k,wl,wh=logbound(t)
 Path(f'Node{j:02}.lean').write_text(f'''import PanelCore
namespace E34Cert
open E34Moment FearlessSeriesBracket
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem nodeq{j:02} : (({r(lo)}:ℚ):ℝ) ≤ q C (({t}:ℕ):ℝ) ∧ q C (({t}:ℕ):ℝ) ≤ (({r(hi)}:ℚ):ℝ) := by
  exact qnode {t} {r(lo)} {r(hi)} (by decide +kernel) (by decide +kernel)
theorem nodelog{j:02} : (({r(wl)}:ℚ):ℝ) ≤ Real.log (({t}:ℕ):ℝ) ∧ Real.log (({t}:ℕ):ℝ) ≤ (({r(wh)}:ℚ):ℝ) := by
  exact lognode {t} {k} {r(wl)} {r(wh)} (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms nodeq{j:02}
#print axioms nodelog{j:02}
end E34Cert
''')
rows=[]
for j,(l,u) in enumerate(zip(nodes,nodes[1:])):
 rl,rh,m,wl,wh,d=bounds(l,u)
 rows.append(dict(i=j,l=l,u=u,rlo=str(rl),rhi=str(rh),m=str(m),wlo=str(wl),whi=str(wh),d=str(d)))
 Path(f'Panel{j:02}.lean').write_text(f'''import Node{j:02}
import Node{j+1:02}
namespace E34Cert
open E34Moment FearlessSeriesBracket MeasureTheory Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem panel{j:02} (hTab : ∀ k < 300, a k = (tab k:ℝ)) :
    (({r(d)}:ℚ):ℝ) ≤ ∫ t in Ioc (({l}:ℕ):ℝ) (({u}:ℕ):ℝ), Real.log t^2*f t := by
  exact cell hTab {l} {u} (by decide) (by decide) {r(rl)} {r(rh)} {r(m)} {r(wl)} {r(wh)} {r(d)}
    (by decide +kernel) (by decide +kernel) nodeq{j+1:02}.1 nodeq{j:02}.2
    (by decide +kernel) (by decide +kernel) nodelog{j:02}.1 nodelog{j+1:02}.2 (by decide +kernel)
#print axioms panel{j:02}
end E34Cert
''')
print('candidate exact rational lower bound',sum(F(row['d']) for row in rows),'cells',len(rows))
Path('certificate.json').write_text(json.dumps(rows,indent=2)+'\n')
