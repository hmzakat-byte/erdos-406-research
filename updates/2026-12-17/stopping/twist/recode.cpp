// Ternary recodings of a clean output. 64-bit GNU/Linux and GMP.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <sstream>
#include <algorithm>
#include <array>
#include <vector>
#include <omp.h>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
constexpr int H=120;
Z p[2*H+5];
unsigned char first2[59049];
Z red(const Z&v,const Z&m){Z z;mpz_mod(z.get_mpz_t(),v.get_mpz_t(),m.get_mpz_t());return z;}
Z power(const Z&x,const Z&e,const Z&m){Z z;mpz_powm(z.get_mpz_t(),x.get_mpz_t(),e.get_mpz_t(),m.get_mpz_t());return z;}
struct Scan {
 int a,r,mu,h;
 Z m,L,Y,F,mat[H][3],inc[H][3],Q[H+1],y[H+1],prefix[H+1];
 U nodes=0,stops=0;
 int depth=0,rel=0,gap=0;
 Z best=0,brel=0,bgap=0;
 Scan(int a_,int r_,int mu_,int h_):a(a_),r(r_),mu(mu_),h(h_){
  m=p[r+1+H]; F=power(-2,p[r],m);
  Y=power(-2,a,m);L=red(Y,p[r+1]);
  y[0]=(Y-L)/p[r+1];
  Z step=F;
  for(int j=0;j<H;j++){
   for(int t=1;t<=2;t++){
    Z w=power(step,t,m);
    assert((w-1)%p[r+1+j]==0);
    inc[j][t]=red((w-1)/p[r+1+j]*L,p[H-j]);
    mat[j][t]=red((w-1)/p[j],p[H-j]);
   }
   step=power(step,3,m);
  }
 }
 void go(int i,int cost,int carry,int top){
  ++nodes;
  assert(i<H);
  if(i>depth)depth=i,best=prefix[i];
  Z& s=y[i]; // (y(t) mod 3^H) / 3^i
  if(top && ((a+mpz_odd_p(prefix[i].get_mpz_t()))%2==0)){
   ++stops;
   int off=i;Z t=s;
   while(off<H){
     int e=first2[mpz_tdiv_q_ui(t.get_mpz_t(),t.get_mpz_t(),59049)];
     if(e<10){off+=e;break;}
     off+=10;
   }
   assert(off<H);
   int f=off+1,d=f-i+int(a<0&&prefix[i]==1);
   if(f>rel)rel=f,brel=prefix[i];
   if(d>gap)gap=d,bgap=prefix[i];
  }
  int v=mpz_fdiv_ui(s.get_mpz_t(),3);
  for(int d=0;d<=1;d++){
   int z=(v+3-d)%3;
   if(!i&&!z)continue;
   int w=(z!=(d?mu%3:mu/3));
   int b=(w+13)%3-1;
   if(cost+int(b!=0)>h)continue;
   if(z){
    y[i+1]=s+inc[i][z]+mat[i][z]*(Q[i]+p[i]*s);
    mpz_mod(y[i+1].get_mpz_t(),y[i+1].get_mpz_t(),p[H-i].get_mpz_t());
    prefix[i+1]=prefix[i]+p[i]*z;
   }else y[i+1]=s,prefix[i+1]=prefix[i];
   assert(mpz_fdiv_ui(y[i+1].get_mpz_t(),3)==U(d));
   mpz_tdiv_q_ui(y[i+1].get_mpz_t(),y[i+1].get_mpz_t(),3);
   Q[i+1]=Q[i]+d*p[i];
   go(i+1,cost+int(b!=0),(w-b)/3,z);
  }
 }
 string run(){
  go(0,0,0,0);
  ostringstream out;
  out<<a<<' '<<r<<' '<<mu<<' '<<h<<' '<<nodes<<' '<<stops<<' '<<depth<<' '<<best<<' '<<rel<<' '<<brel<<' '<<gap<<' '<<bgap<<"\n";
  return out.str();
 }
};
int main(int argc,char**argv){
 p[0]=1;for(int i=1;i<=2*H+3;i++)p[i]=3*p[i-1];
 for(U i=0;i<59049;i++){
   U t=i,k=0;while(k<10&&t%3!=2)t/=3,k++;
   first2[i]=k;
 }
 vector<array<int,3>> jobs;
 for(int a:{0,2,8,-1,-3})for(int r=(a==8||a==-1?3:2);r<=H;r++)for(int mu=0;mu<9;mu++)jobs.push_back({a,r,mu});
 int h=argc>1?atoi(argv[1]):9;
 int n=argc>2?atoi(argv[2]):int(jobs.size());
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<n;i++){
  auto job=jobs[i];Scan s(job[0],job[1],job[2],h);
  string line=s.run();
  #pragma omp critical
  {cout<<line<<flush;}
 }
}
