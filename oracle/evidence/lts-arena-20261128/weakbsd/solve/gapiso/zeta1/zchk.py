R=range(4)
ok={'Tp':1,'Tm':1,'Lp':1,'Lm':1}
for a in R:
 for b in R:
  for h in R:
   for d in R:
    if (a*d-b*2*h-1)%4: continue
    e=a*(b-h)
    ok['Tp']&= (e-(a*((b-a)-h)+1))%4==0
    ok['Tm']&= (e-(a*((b+a)-h)-1))%4==0
    ok['Lp']&= (e-((a-2*b)*(b-(h-d))-1))%4==0
    ok['Lm']&= (e-((a+2*b)*(b-(h+d))+1))%4==0
print(ok)
