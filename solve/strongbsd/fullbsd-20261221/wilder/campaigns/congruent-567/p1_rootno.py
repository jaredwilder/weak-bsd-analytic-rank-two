import subprocess, json
gp = r'''
bad=0;tot=0;
for(n=1,1999, if(issquarefree(n), r=n%8; if(r!=4&&r!=0, tot++; w=ellrootno(ellinit([0,0,0,-n^2,0])); want=if(r==5||r==6||r==7,-1,1); if(w!=want, bad++; print("BAD ",n," ",w)))));
print("TOT ",tot," BAD ",bad);
'''
out = subprocess.run(["gp","-q","-f"], input=gp, capture_output=True, text=True).stdout
print(out.strip())
tot = int(out.split("TOT ")[1].split()[0]); bad = int(out.split("BAD ")[-1].split()[0])
print(json.dumps({"p1_rootno_match": 1 if (bad == 0 and tot > 1000) else 0}))
