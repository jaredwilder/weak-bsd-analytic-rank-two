from subprocess import run
from hashlib import sha256
from pathlib import Path
N=100000
p=run(['gp','-q'],input=f'E=ellinit([0,0,0,-6786025,0]); v=ellan(E,{N});for(n=1,{N},if(v[n]!=0,print(n,",",v[n])))\n',text=True,capture_output=True,check=True)
lines=p.stdout.splitlines()
assert lines and all(len(row.split(','))==2 for row in lines)
path=Path(__file__).with_name('E2605_coefficients_100k_nonzero.csv')
content='n,an\n'+ '\n'.join(lines)+'\n'
path.write_text(content)
print('nonzero',len(lines),'positive',sum(int(s.split(',')[1])>0 for s in lines),'negative',sum(int(s.split(',')[1])<0 for s in lines))
print('sha256',sha256(content.encode()).hexdigest())
print('bytes',len(content))
