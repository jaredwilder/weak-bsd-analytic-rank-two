from symbol import *
def eliminate(rows,goal):
 # keep track of sparse row combinations
 basis={}; used=[]
 for j,r in enumerate(rows):
  a=list(map(Q,r)); c={j:Q(1)}
  for p,(b,v) in sorted(basis.items()):
   z=a[p]
   if z:
    a=[x-z*y for x,y in zip(a,b)]
    for k,t in v.items():c[k]=c.get(k,Q(0))-z*t
  p=next((k for k,x in enumerate(a) if x),None)
  if p is None:continue
  z=a[p];a=[x/z for x in a];c={k:t/z for k,t in c.items() if t}
  basis[p]=a,c;used.append(j)
 a=list(map(Q,goal)); c={}
 for p,(b,v) in sorted(basis.items()):
  z=a[p]
  if z:
   a=[x-z*y for x,y in zip(a,b)]
   for k,t in v.items():c[k]=c.get(k,Q(0))+z*t
 assert not any(a)
 c={k:t for k,t in c.items() if t}
 assert all(sum(c[j]*rows[j][i] for j in c)==goal[i] for i in range(len(goal)))
 return c
def fmt(x):
 x=Q(x)
 return '('+str(x.numerator)+(' / '+str(x.denominator) if x.denominator!=1 else '')+')'
def lin(row):
 return ' + '.join(f'{fmt(a)} * x {i}' for i,a in enumerate(row) if a) or '0'
data=json.load(open('symbol.json'))
f=open('CrossCloseSymbols.lean','w')
f.write('import Mathlib\nnamespace CrossCloseSymbols\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n')
for t in data:
 d=t['d'];rows=t['rows'];w=t['weights'];ref=t['reference'];ratio=Q(t['ratio']);goal=[Q(a)-ratio*b for a,b in zip(w,ref)]
 c=eliminate(rows,goal)
 print(d,len(c),max(abs(v) for v in c.values()))
 f.write(f'theorem twist{d}_exact (x : Fin 48 → ℂ)\n')
 for j in c:f.write(f'    (h{j} : {lin(rows[j])} = 0)\n')
 f.write(f'    : {lin(w)} = {fmt(ratio)} * ({lin(ref)}) := by\n')
 f.write('  linear_combination '+' + '.join(f'{fmt(v)} * h{j}' for j,v in c.items())+'\n')
 f.write(f'#print axioms twist{d}_exact\n')
 # independent exact verification row algebra in JSON
 t['certificate']={str(j):str(v) for j,v in c.items()}
f.write('end CrossCloseSymbols\n')
json.dump(data,open('symbol_cert.json','w'),indent=2)
