from pathlib import Path
import math,hashlib,sys,ast,json,concurrent.futures
w=Path(__file__).parent
sys.path.insert(0,str(w.parent))
from FearlessScaleExperiment import CURVES, factors,trace

def calculate(row):
    name,N,a,r,limit=row
    limits=[x for x in (100,1000,3000,10000,30000) if x<=limit]
    sums=[[0.,0.,0.] for _ in limits]
    primes=[p for p in range(2,limit+1) if all(p%d for d in range(2,math.isqrt(p)+1))]
    a1,a2,a3,a4,a6=a
    for p in primes:
        if p==2: ap=trace(p,a)
        else:
            chi=bytearray([0])*p
            for x in range(1,p):chi[x*x%p]=1
            A,B,D,F=4%p,(a1*a1+4*a2)%p,(2*a1*a3+4*a4)%p,(a3*a3+4*a6)%p
            f,d,dd,ddd=F,(A+B+D)%p,(6*A+2*B)%p,(6*A)%p
            ct=0
            for x in range(p):
                ct+=chi[f]*2-1 if f else 0
                f+=d
                if f>=p:f-=p
                d+=dd
                if d>=p:d-=p
                dd+=ddd
                if dd>=p:dd-=p
            ap=-ct
        if p<=100:assert ap==trace(p,a),(name,p,ap,trace(p,a))
        b=0 if N%p==0 else p
        prev,cur,pp,k=2,ap,p,1
        while pp<=limit:
            for i,x in enumerate(limits):
                if pp<=x:sums[i][min(k,3)-1]+=cur*math.log(p)/pp
            prev,cur=cur,ap*cur-b*prev;pp*=p;k+=1
    out=[]
    for x,ss in zip(limits,sums):
        p1,p2,ph=[v/math.log(x) for v in ss]; est=-(p1+p2+ph)
        out.append(dict(curve=name,reference_rank=r,cutoff=x,prime=p1,square=p2,higher=ph,raw_rank_estimate=est,band_pass=abs(est-r)<=.5))
    return out

if __name__=='__main__':
    rows=list(CURVES)
    eligible=[]
    for line in (w.parent/'FearlessCremona00000-09999.txt').read_text().splitlines():
        N,iso,num,model,r,t=line.split();N=int(N)
        if num!='1' or any(e!=1 for p,e in factors(N)):continue
        label=f'{N}{iso}{num}'
        if label in {x[0] for x in rows}:continue
        eligible.append((label,N,tuple(ast.literal_eval(model)),int(r)))
    eligible.sort(key=lambda x:hashlib.sha256(('campaign3-prime-v1:'+x[0]).encode()).hexdigest())
    rows+=eligible[:32]
    args=[(*r,30000 if i<5 else 3000) for i,r in enumerate(rows)]
    (w/'probe_inputs.json').write_text(json.dumps(args,indent=2))
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        out=[x for rr in ex.map(calculate,args) for x in rr]
    (w/'probe_results.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in out))
    print('Independent prime-trace prefix controls PASS',len(rows))
    for cutoff in [100,1000,3000,10000,30000]:
        d=[x for x in out if x['cutoff']==cutoff]
        print('cutoff',cutoff,'samples',len(d),'band',sum(x['band_pass'] for x in d),'mean_abs_error',sum(abs(x['raw_rank_estimate']-x['reference_rank']) for x in d)/len(d))
    for x in out:
        if x['cutoff']==30000:print(x)
