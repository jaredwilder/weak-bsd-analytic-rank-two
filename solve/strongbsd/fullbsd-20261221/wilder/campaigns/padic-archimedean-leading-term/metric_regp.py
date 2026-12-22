import subprocess, json, re
gp = r'''E=ellinit([0,0,0,-1156,0]);G=[[-16,120],[-2,48]];forprime(p=5,99,if(p%4==1&&p!=17,R=ellpadicregulator(E,p,12,G);print(p," ",valuation(R,p))))'''
out = subprocess.run(["gp","-q"], input=gp+"\n", capture_output=True, text=True, timeout=1200).stdout
v = {int(a): int(b) for a, b in re.findall(r"^(\d+) (\d+)$", out, re.M)}
print(out)
print(json.dumps({"e34_ord_primes_regp_nonzero": sum(1 for b in v.values() if b < 12), "ord_primes": len(v)}))
