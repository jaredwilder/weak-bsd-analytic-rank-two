default(realprecision,115);
e=ellinit([0,0,0,-2605^2,0]);
cc=2*Pi/sqrt(217152800);
print("cc=",cc);
for(i=1,5,n=i*100000;tt=getabstime();a=ellan(e,n);v=eint1(cc,n);h=sum(k=1,n,a[k]*v[k]/(k*cc));q=exp(-cc);tb=exp(-(n+1)*cc)/cc^2/(1-q);print("n=",n," H1approx=",h," coeffTailBound=",tb," ms=",getabstime()-tt));
