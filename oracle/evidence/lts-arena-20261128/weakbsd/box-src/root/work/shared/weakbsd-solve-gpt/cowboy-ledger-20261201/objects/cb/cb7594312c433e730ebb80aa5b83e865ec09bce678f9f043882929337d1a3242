#include <bits/stdc++.h>
using namespace std;
struct Curve{string label; int N,r; array<long long,5>a;};
int mod(long long a,int p){a%=p;return a<0?a+p:a;}
int main(){
 vector<Curve> curves; Curve c;
 while(cin>>c.label>>c.N>>c.r>>c.a[0]>>c.a[1]>>c.a[2]>>c.a[3]>>c.a[4])curves.push_back(c);
 const int X=30000; vector<int> ps; vector<bool> isp(X+1,true); isp[0]=isp[1]=false;
 for(int p=2;p<=X;p++)if(isp[p]){ps.push_back(p);if(p*p<=X)for(int j=p*p;j<=X;j+=p)isp[j]=false;}
 vector<int> limits={100,1000,10000,30000};
 for(int ci=0;ci<(int)curves.size();ci++){
 auto &C=curves[ci]; int xmax=ci<5?30000:10000;
 vector<array<long double,3>> sums(limits.size());
 for(int p:ps){if(p>xmax)break;
  int ap=0;
  auto [a1,a2,a3,a4,a6]=C.a;
  if(p==2){int ct=0;for(int x=0;x<2;x++)for(int y=0;y<2;y++)ct+=mod(y*y+a1*x*y+a3*y-x*x*x-a2*x*x-a4*x-a6,2)==0;ap=p-ct;}
  else {
   vector<signed char> chi(p,-1);chi[0]=0;
   for(int x=1;x<p;x++)chi[(long long)x*x%p]=1;
   long long A=4LL,B=mod(a1*a1+4*a2,p),D=mod(2*a1*a3+4*a4,p),F=mod(a3*a3+4*a6,p);
   // Exact cubic differences modulo p; O(p), no large powers in loop.
   long long f=F,d=mod(A+B+D,p),dd=mod(6*A+2*B,p),ddd=mod(6*A,p);
   int sum=0;for(int x=0;x<p;x++){sum+=chi[f];f+=d;if(f>=p)f-=p;d+=dd;if(d>=p)d-=p;dd+=ddd;if(dd>=p)dd-=p;}
   ap=-sum;
  }
  long long b=C.N%p==0?0:p; long long v0=2,v1=ap;
  long long pp=p; int k=1;
  long double lp=logl(p);
  while(pp<=xmax){
   long long v=v1;
   for(int i=0;i<(int)limits.size();i++)if(pp<=limits[i]&&limits[i]<=xmax)
       sums[i][min(k,3)-1]+=(long double)v*lp/pp;
   if(pp>xmax/p)break;
   long long v2=ap*v1-b*v0;v0=v1;v1=v2;pp*=p;k++;
  }
 }
 for(int i=0;i<(int)limits.size();i++){if(limits[i]>xmax)continue;
 long double d=logl(limits[i]);cout<<C.label<<" "<<C.r<<" "<<limits[i]<<" "<<setprecision(14)
 <<(double)(sums[i][0]/d)<<" "<<(double)(sums[i][1]/d)<<" "<<(double)(sums[i][2]/d)<<" "<<(double)(-(sums[i][0]+sums[i][1]+sums[i][2])/d)<<"\n";
 }
 }
}
