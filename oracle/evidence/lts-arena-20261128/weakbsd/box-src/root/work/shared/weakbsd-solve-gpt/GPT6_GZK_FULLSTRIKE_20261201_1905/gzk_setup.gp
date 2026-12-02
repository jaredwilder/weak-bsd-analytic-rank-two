\p 48
E=ellinit([0,0,0,-2605^2,0]);
N=ellglobalred(E)[1];
print("E2605_N=",N,"; root=",ellrootno(E));
Ds=[-3,-4,-7,-8,-11,-15,-19,-20,-23,-24,-31,-35,-39,-40,-43,-47,-55,-59,-67,-71,-79,-83,-87,-91,-95,-103,-111,-119,-127,-131,-139,-151];
print("E2605_HS_2_5_521");
for(i=1,#Ds,d=Ds[i]; if(isfundamental(d)&&kronecker(d,2)==1&&kronecker(d,5)==1&&kronecker(d,521)==1,print([d,qfbclassno(d)])));
print("quadclassunit(-31)=",quadclassunit(-31));
D=-31;Et=ellinit([0,0,0,-(2605*31)^2,0]);print("TWIST_N=",ellglobalred(Et)[1],"; root=",ellrootno(Et));
quit;
