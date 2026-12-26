import subprocess, json
gp = r'''
ok=0;tot=0;
for(n=1,200, if(issquarefree(n)&&(n%8==5||n%8==6||n%8==7), tot++; E=ellinit([0,0,0,-n^2,0]); G=iferr([ellheegner(E)],er,[]); if(#G==0, G=ellratpoints(E,10^4)); found=0;for(i=1,#G, P=G[i]; x=P[1];y=P[2]; if(y!=0, a=abs((x^2-n^2)/y); b=abs(2*n*x/y); c=(x^2+n^2)/y; if(a>0&&b>0&&a^2+b^2==c^2&&a*b/2==n, found=1)));if(found, ok++, print("MISS ",n))));
print("TOT ",tot," OK ",ok);
'''
out = subprocess.run(["gp","-q","-f","-s","1G"], input=gp, capture_output=True, text=True).stdout
print(out.strip()[-2000:])
tot=int(out.split("TOT ")[1].split()[0]); ok=int(out.split("OK ")[1].split()[0])
print(json.dumps({"bridge_parity": ok/tot}))
