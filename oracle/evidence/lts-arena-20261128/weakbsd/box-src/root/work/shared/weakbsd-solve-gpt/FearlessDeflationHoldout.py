#!/usr/bin/env python3
"""Prospective deterministic sample of semistable curves.
Reference rank is not used in evaluating q-series, root sign or primitives.
Select by SHA256 of labels; report all sampled outcomes, no cherry picking."""
import hashlib,math,json,ast,concurrent.futures,sys
from FearlessScaleExperiment import factors,coeffs
from pathlib import Path
D=Path(__file__).parent
def read_rows():
    for line in (D/"FearlessCremona00000-09999.txt").read_text().splitlines():
        N,iso,num,model,r,t=line.split();N=int(N)
        if num!='1' or any(e!=1 for p,e in factors(N)):continue
        name=N.__str__()+iso+num
        if name in {"11a1","37a1","389a1","5077a1"}:continue
        yield name,N,tuple(ast.literal_eval(model)),int(r)
def run(row):
    name,N,a,r=row
    lam=2*math.pi/math.sqrt(N); M=math.ceil(45/lam)
    c,eps=coeffs(N,a,M); p=int(eps<0)
    def calc(G):
        U=math.log(45/lam); h=U/G; u=[i*h for i in range(G+1)]; w=[]
        for t in u:
            y=math.exp(t);q=math.exp(-lam*y);v=0.
            for an in reversed(c[1:]):v=(v+an)*q
            w.append(y*v*t**p)
        def tail(v):
            out=[0.]*(G+1)
            for i in range(G-1,-1,-1):out[i]=out[i+1]+h*(v[i]+v[i+1])/2
            return out
        v=tail(w); out=[]
        for j in range(1,4):
            peak=max(map(abs,v)); out.append(dict(origin=v[0],minimum=min(v),maximum=max(v),peak=peak))
            v=tail([2*t*val for t,val in zip(u,v)])
        return out
    a1=calc(512);a2=calc(1024)
    for x,y in zip(a1,a2):
        y["origin_grid_delta"]=abs(x["origin"]-y["origin"])
        y["min_grid_delta"]=abs(x["minimum"]-y["minimum"])
    k=max(1,(r-p)//2); v=a2[k-1]
    tol=max(v["peak"]*1e-5,10*v["min_grid_delta"],1e-11)
    mixed = v["minimum"] < -tol and v["maximum"] > tol
    return dict(curve=name,N=N,ref_rank=r,root_parity=p,depth=k,
        mixed_sign=mixed,deflations=a2,threshold=tol)
def main():
    rows=list(read_rows());rows.sort(key=lambda r:hashlib.sha256(("fearless-deflation-v1:"+r[0]).encode()).hexdigest())
    # Primary 400 rank-blind; then supplemental 100 rank-two cases, disjoint.
    chosen=rows[:400]; used={r[0] for r in chosen}; extra=[r for r in rows if r[3]==2 and r[0] not in used][:100]
    print(json.dumps({"eligible":len(rows),"primary":len(chosen),"supplemental_rank_two":len(extra)}),file=sys.stderr)
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        for i,out in enumerate(ex.map(run,chosen+extra,chunksize=4)):
            out["cohort"]="rank_blind" if i<len(chosen) else "rank_two_supplement"
            print(json.dumps(out,sort_keys=True),flush=True)
if __name__=="__main__":main()
