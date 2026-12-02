from pathlib import Path
import math,hashlib,sys,ast,subprocess,json
w=Path(__file__).parent
sys.path.insert(0,str(w.parent))
from FearlessScaleExperiment import CURVES, factors,trace
rows=list(CURVES)
eligible=[]
for line in (w.parent/'FearlessCremona00000-09999.txt').read_text().splitlines():
 N,iso,num,model,r,t=line.split(); N=int(N)
 if num!='1' or any(e!=1 for p,e in factors(N)):continue
 label=f'{N}{iso}{num}'
 if label in {x[0] for x in rows}:continue
 eligible.append((label,N,tuple(ast.literal_eval(model)),int(r)))
eligible.sort(key=lambda x:hashlib.sha256(('campaign3-prime-v1:'+x[0]).encode()).hexdigest())
rows+=eligible[:32]
(w/'probe_inputs.json').write_text(json.dumps(rows,indent=2))
inputs=''.join(f'{name} {N} {r} '+ ' '.join(map(str,a))+'\n' for name,N,a,r in rows)
p=subprocess.run([str(w/'prime_probe')],input=inputs,text=True,capture_output=True,check=True)
out=[]
for l in p.stdout.splitlines():
 n,r,x,p1,p2,ph,estimate=l.split()
 rec=dict(curve=n,reference_rank=int(r),cutoff=int(x),prime=float(p1),square=float(p2),higher=float(ph),raw_rank_estimate=float(estimate))
 rec['band_pass']=abs(rec['raw_rank_estimate']-rec['reference_rank'])<=.5
 out.append(rec)
(w/'probe_results.jsonl').write_text(''.join(json.dumps(x)+'\n' for x in out))
# independently check the first two layers for p<=100, all curves with Python point counting
for name,N,a,r in rows:
 acc=[0.,0.,0.]
 for q in range(2,101):
  if any(q%d==0 for d in range(2,math.isqrt(q)+1)):continue
  ap=trace(q,a);b=0 if N%q==0 else q
  prev,cur=2,ap;pp=q;k=1
  while pp<=100:
   acc[min(k,3)-1]+=cur*math.log(q)/pp
   prev,cur=cur,ap*cur-b*prev;pp*=q;k+=1
 rr=next(x for x in out if x['curve']==name and x['cutoff']==100)
 assert max(abs(rr[key]-val/math.log(100)) for key,val in zip(('prime','square','higher'),acc))<1e-10,(name,rr,acc)
print('Independent point-count prefix controls PASS',len(rows))
for cutoff in [100,1000,10000,30000]:
 d=[x for x in out if x['cutoff']==cutoff]
 print('cutoff',cutoff,'samples',len(d),'band',sum(x['band_pass'] for x in d),'mean_abs_error',sum(abs(x['raw_rank_estimate']-x['reference_rank']) for x in d)/len(d))
for x in out:
 if x['cutoff']==30000:print(x)
