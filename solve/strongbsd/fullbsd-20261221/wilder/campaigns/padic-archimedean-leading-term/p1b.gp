default(parisizemax,8000000000)
E=ellinit([0,0,0,-1156,0])
forprime(p=5,99,if(p%4==1&&p!=17,iferr(B=ellpadicbsd(E,p,4);print("PBSD ",p," ",B),e,print("PBSDERR ",p," ",e))))
