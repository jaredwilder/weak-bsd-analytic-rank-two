from pathlib import Path
S=10**12
lo=[S]; hi=[S]
for i in range(1000):
    lo.append(lo[-1]*986339953000//S)
    hi.append(hi[-1]*986339953001//S+1)
tabs={p:[0 if i==0 else (1 if pow(i,(p-1)//2,p)==1 else -1) for i in range(p)] for p in (5,31,521)}
rows=[]
for x in range(-1000,1001):
    a=0
    if x%2==1:
        for y in range(-1000,1001,2):
            if (x+y)%4!=1: continue
            n=x*x+y*y
            if n>1000000: continue
            c=x
            for p in tabs: c*=tabs[p][n%p]
            a+=c*(lo[(n+999)//1000] if c>=0 else hi[n//1000])//n
    rows.append(a)
print("prefix candidate",sum(rows),"tail",hi[-1])
size=10
names=[]
for start in range(0,2001,size):
    count=min(size,2001-start); val=sum(rows[start:start+count]); name=f'BinBlock{start:04d}'; names.append(name)
    Path(name+'.lean').write_text(f'import BinnedRows\nnamespace CrossCloseLattice\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\ntheorem block_{start} : blockSum {start} {count} = ({val}:ℤ) := by decide +kernel\n#print axioms block_{start}\nend CrossCloseLattice\n')
Path('blocks.txt').write_text('\n'.join(names)+'\n')
lines=['import '+n for n in names]+['namespace CrossCloseLattice','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
# build chain backwards, each uses prior split and literal addition
for start in reversed(range(0,2001,size)):
    count=min(size,2001-start); val=sum(rows[start:]); rest=2001-start-count
    lines.append(f'theorem suffix_{start} : blockSum {start} {2001-start} = ({val}:ℤ) := by')
    if rest:
        lines += [f'  rw [show (2001-{start}:ℕ)={count}+{rest} by decide,blockSplit,block_{start}]',f'  rw [show ({start}+{count}:ℕ)={start+count} by decide,suffix_{start+count}]','  norm_num']
    else: lines+= [f'  exact block_{start}']
lines+=['#print axioms suffix_0','end CrossCloseLattice']
Path('BinnedCertificate.lean').write_text('\n'.join(lines)+'\n')
