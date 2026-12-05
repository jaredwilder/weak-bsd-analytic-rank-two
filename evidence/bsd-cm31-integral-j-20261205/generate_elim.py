from pathlib import Path
class P:
    def __init__(self,v=0): self.d=v.d.copy() if isinstance(v,P) else (v if isinstance(v,dict) else ({(0,0):v} if v else {}))
    def __add__(a,b):
        d=a.d.copy()
        for k,v in P(b).d.items():d[k]=d.get(k,0)+v
        return P({k:v for k,v in d.items() if v})
    __radd__=__add__
    def __neg__(a):return P({k:-v for k,v in a.d.items()})
    def __sub__(a,b):return a+-P(b)
    def __rsub__(a,b):return P(b)+-a
    def __mul__(a,b):
        d={}
        for (i,j),v in a.d.items():
            for (k,l),w in P(b).d.items():
                q=(i+k,j+l);d[q]=d.get(q,0)+v*w
        return P({k:v for k,v in d.items() if v})
    __rmul__=__mul__
    def __pow__(a,n):
        out=P(1)
        for _ in range(n):out=out*a
        return out
    def lean(a):
        if not a.d:return '0'
        return ' + '.join('('+str(v)+':ℂ)'+(' * x^'+str(i) if i else '')+(' * y^'+str(j) if j else '') for (i,j),v in sorted(a.d.items(),reverse=True))
x=P({(1,0):1});y=P({(0,1):1})
A=lambda x:-x**2+1488*x-162000
B=lambda x:1488*x**2+40773375*x+8748000000
C=lambda x:x**3-162000*x**2+8748000000*x-157464000000000
def N(A,B,C,d,e,f):
    b0=-d*C;b1=f-d*B;b2=e-d*A;c0=-b2*C;c1=b0-b2*B;c2=b1-b2*A
    return f*(b1*c2-b2*c1)-b0*(e*c2-d*c1)+c0*(e*b2-d*b1)
p=y**3+A(x)*y**2+B(x)*y+C(x)
r=N(A(x),B(x),C(x),A(y)-A(x),B(y)-B(x),C(y)-C(x))
q=P(0)
while r.d and max(j for i,j in r.d)>=3:
    j=max(j for i,j in r.d)
    s=P({(i,j-3):v for (i,k),v in r.d.items() if k==j})
    q+=s;r-=s*p
d,e,f=[P({(i,0):v for (i,k),v in r.d.items() if k==j}) for j in [2,1,0]]
n=N(A(x),B(x),C(x),d,e,f)
factors=[(x-16581375,2),(x-287496,2),(x-8000,5),(x-1728,5),(x+3375,12),(x**2-52250000*x+12167000000,1),(x**3+3491750*x**2-5151296875*x+12771880859375,2),(x**3+39491307*x**2-58682638134*x+1566028350940383,2)]
prod=P(1)
for h,m in factors:prod*=h**m
assert n.d==prod.d or n.d==(-prod).d
sign=1 if n.d==prod.d else -1
print('quotient',len(q.d),'remainder',len(r.d),'degree',max(i for i,j in n.d),'sign',sign)
s='''import CubicNorm
namespace BSDCM
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
'''
for nm,pol in [('rd',d),('re',e),('rf',f)]:
    s+=f'def {nm} (x:ℂ) : ℂ := {pol.lean()}\n'
s+=f'def rq (x y:ℂ) : ℂ := {q.lean()}\n'
s+='''theorem reduce_norm (x y:ℂ) :
    norm3 (A x) (B x) (C0 x) (A y-A x) (B y-B x) (C0 y-C0 x) =
      rq x y * Phi x y + (rd x*y^2+re x*y+rf x) := by
  unfold norm3 A B C0 rq Phi rd re rf
  ring
theorem triangle_norm2 (x y z:ℂ) (hxy:Phi x y=0) (hyz:Phi y z=0) (hzx:Phi z x=0) :
    norm3 (A x) (B x) (C0 x) (rd x) (re x) (rf x)=0 := by
  have H := triangle_norm x y z ((Phi_symm z x).symm.trans hzx) hyz
  rw [reduce_norm,hxy,mul_zero,zero_add] at H
  exact norm3_zero _ _ _ _ _ _ y ((phi_eq x y).symm.trans hxy) H
def H31 (x:ℂ) := x^3+39491307*x^2-58682638134*x+1566028350940383
def H23 (x:ℂ) := x^3+3491750*x^2-5151296875*x+12771880859375
def H15 (x:ℂ) := x^2-52250000*x+12167000000
def annihilator (x:ℂ) :=
  (x-16581375)^2*(x-287496)^2*(x-8000)^5*(x-1728)^5*(x+3375)^12*
  H15 x*(H23 x)^2*(H31 x)^2
'''
s+=f'''theorem norm_factor (x:ℂ) :
    norm3 (A x) (B x) (C0 x) (rd x) (re x) (rf x) = ({sign}:ℂ)*annihilator x := by
  unfold norm3 A B C0 rd re rf annihilator H15 H23 H31
  ring
theorem triangle_annihilator (x y z:ℂ) (hxy:Phi x y=0) (hyz:Phi y z=0) (hzx:Phi z x=0) :
    annihilator x=0 := by
  have H := triangle_norm2 x y z hxy hyz hzx
  rw [norm_factor] at H
  exact (mul_eq_zero.mp H).resolve_left (by norm_num)
theorem actual_annihilator (i:Fin 3) : annihilator (j (actual i))=0 := by
  apply triangle_annihilator _ (j (actual1 i)) (j (actual2 i))
  · exact Phi_two (actual i)
  · exact Phi_two (actual1 i)
  · rw [←actual_j_cycle i]
    exact Phi_two (actual2 i)
#print axioms reduce_norm
#print axioms triangle_norm2
#print axioms norm_factor
#print axioms triangle_annihilator
#print axioms actual_annihilator
end
end BSDCM
'''
Path('CMAnnihilator.lean').write_text(s)
