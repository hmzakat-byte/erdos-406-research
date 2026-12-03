// g++ -O3 -march=native -fopenmp -std=c++17 band.cpp -lgmpxx -lgmp -o band
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <chrono>
#include <stdexcept>
using namespace std;
using Z=mpz_class;using U=uint64_t;using V=__uint128_t;using I=uint32_t;
static_assert(sizeof(unsigned long)==8);
void need(bool b){if(!b)throw runtime_error("certificate check failed");}
constexpr U pow3(int n){return n?3*pow3(n-1):1;}
Z p3(int n){Z z;mpz_ui_pow_ui(z.get_mpz_t(),3,n);return z;}
Z modpow(const Z&a,const Z&b,const Z&m){Z z;mpz_powm(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t(),m.get_mpz_t());return z;}
U small(const Z&z){need(z.fits_ulong_p());return z.get_ui();}
V wide(const Z&z){return (V(small(z>>64))<<64)|z.get_ui();}
#ifndef WIDTH
#define WIDTH 43
#endif
constexpr int L=WIDTH,j=17,m=27,k=35,d=k-m,h=L-k;
static_assert(7<=h&&h<=10);
constexpr U B=pow3(d),M=pow3(j),R=B*M,T=pow3(h),bin=T/3,nb=M/bin,N=1u<<j;
constexpr int H1=64,H2=76,H3=88,H4=176,F=18;
static_assert(H1==k+1+j+11&&H1-2*(m+1)<=d&&H2<=3*(m+1)&&2*(m+1)>=k+j+1);
const Z endmod=p3(H4),mod0=p3(m+1),mod1=p3(H1-m-1),mod2=p3(H2-m-1),mod3=p3(H3-m-1);
Z offset,base0,step,quad,cubic,fac[m+1][3];
array<uint8_t,1<<F> good11{},good12{};
array<uint8_t,pow3(10)> good10{};
vector<Z> powers[5];
U words[N],low[1<<d];
void mask(int digits,array<uint8_t,1<<F>&good){
 U q=pow3(digits);
 for(I w=0;w<(1u<<digits);w++){
  U x=0;for(int i=0;i<digits;i++)x=3*x+((w>>i)&1);
  // At most one bin of underestimation. Include wrap and both endpoints.
  for(U u=(x<<F)/q+(1u<<F)-1;u<=((x+1)<<F)/q+(1u<<F);++u)good[u%good.size()]=1;
 }
}
void setup(){
 offset=p3(45);base0=modpow(4,offset,endmod);
 fac[0][1]=4;
 for(int i=0;i<=m;i++){
  fac[i][2]=fac[i][1]*fac[i][1]%endmod;
  if(i<m)fac[i+1][1]=fac[i][2]*fac[i][1]%endmod;
 }
 need(fac[m][1]%mod0==1);
 step=(fac[m][1]-1)/mod0;
 quad=mod0*step*step%mod3;
 cubic=quad*mod0*step%mod3;
 mask(11,good11);mask(12,good12);
 good10[0]=1;for(U i=1;i<good10.size();i++)good10[i]=i%3!=2&&good10[i/3];
 for(I i=1;i<N;i++)words[i]=3*words[i>>1]+(i&1);
 for(I i=0;i<(1u<<d);i++)low[i]=words[i];
 Z f=4;for(int i=0;i<5;i++){
  U len=pow3(min(10,L-10*i));powers[i].reserve(len);powers[i].push_back(1);
  for(U u=1;u<len;u++)powers[i].push_back(powers[i].back()*f%endmod);
  f=powers[i].back()*f%endmod;
 }
}
struct Count{U bases=0,boxes=0,test2=0,test3=0,exact=0;void add(const Count&c){
 bases+=c.bases;boxes+=c.boxes;test2+=c.test2;test3+=c.test3;exact+=c.exact;
}};
struct Job{U r;Z x;};
vector<Job> jobs;
void roots(int i,U r,const Z&x){
 if(i==j){jobs.push_back({r,x});return;}
 int ct=0;
 for(int a=0;a<3;a++){
  Z z=a?(x*fac[i][a])%endmod:x;
  if(mpz_fdiv_ui(z.get_mpz_t(),pow3(i+2))/pow3(i+1)==2)continue;
  ct++;roots(i+1,r+a*pow3(i),z);
 }
 need(ct==2);
}
U inverse(U a){
 // Newton iteration in Z/3^26
 need(a%3);U b=a%3;
 for(int i=0;i<5;++i){U c=V(a)*b%R;b=V(b)*(R+2-c)%R;}
 need(V(a)*b%R==1);return b;
}
struct Table{
 vector<I> first=vector<I>(nb+6),cursor=vector<I>(nb),vals=vector<I>(2*N),tmp=vector<I>(N);
 void build(U mul){
  fill(first.begin(),first.end(),0);
  for(I i=0;i<N;i++){U a=words[i]*mul%M;tmp[i]=a;++first[a/bin+1];}
  for(I i=0;i<nb;i++){first[i+1]+=first[i];cursor[i]=first[i];}
  for(I a:tmp)vals[cursor[a/bin]++]=a;
  for(I i=1;i<=4;i++)first[nb+i]=N+first[i];
  for(I i=0;i<first[4];i++)vals[N+i]=M+vals[i];
 }
};
struct Phases{
 U a1,b1,c1;V a2,b2,c2;
 Z a,b,c,x;bool third=false;V a3,b3,c3,d3;
 static U f1(const Z&z){return small(((z%mod1)<<64)/mod1);}
 static V fn(const Z&z,const Z&mod){return wide(((z%mod)<<120)/mod);}
 Phases(const Z&xx):a(xx/mod0%mod3),b(xx*step%mod3),c(xx*quad%mod3),x(xx){
  a1=f1(a);b1=f1(b);c1=f1(c);
  a2=fn(a,mod2);b2=fn(b,mod2);c2=fn(c,mod2);
 }
 bool more(U u){
  if(!third){
   third=true;a3=fn(a,mod3);b3=fn(b,mod3);c3=fn(c,mod3);d3=fn(x*cubic,mod3);
  }
  V v=u,w=v*(v+2-3)/2;
  V bin3=(u<3?0:w*(u-2)/3);
  return good12[I((a3+b3*v+c3*w+d3*bin3)>>(120-F))&((1u<<F)-1)];
 }
};
void finaltest(U r,U u){
 V n=V(pow3(m))*u+r;Z x=base0;
 for(int i=0;i<5;i++){x=x*powers[i][n%pow3(10)]%endmod;n/=pow3(10);}
 need(n==0);
 while(x>0){
  if(!good10[mpz_fdiv_ui(x.get_mpz_t(),pow3(10))])return;
  x/=pow3(10);
 }
 cerr<<"UNRESOLVED r "<<r<<" u "<<u<<endl;need(false);
}
void leaf(U r,const Z&x,U inv0,const Table&t,Count&ct){
 ++ct.bases;
 Phases f(x);
 U inv=inverse(small(f.b%R));need(inv%M==inv0);
 U z=V(inv)*(R-small(f.a%R))%R;
 for(U w:low){
  U y=(z+inv*w)%R; // R*B fits 64 bits
  U v=y%B,start=M-y/B;if(start==M)start=0;
  U a=f.a1+f.b1*v+f.c1*(v*(v-1)/2);
  U b=f.b1*B;
  U i=start/bin;
  const I *p=t.vals.data()+t.first[i],*e=t.vals.data()+t.first[i+4];
  ct.boxes+=e-p;
  for(;p!=e;p++){
   U delta=U(*p)-start;
   if(!good11[(a+b*delta)>>(64-F)]||delta>=T)continue;
   ++ct.test2;U u=v+B*delta;V w2=V(u)*(u-1)/2;
   if(!good12[I((f.a2+f.b2*u+f.c2*w2)>>(120-F))&((1u<<F)-1)])continue;
   ++ct.test3;if(!f.more(u))continue;
   ++ct.exact;finaltest(r,u);
  }
 }
}
void visit(int i,U r,const Z&x,U inv,const Table&t,Count&ct){
 if(i==m){leaf(r,x,inv,t,ct);return;}
 int n=0;
 for(int a=0;a<3;a++){
  Z z=a?(x*fac[i][a])%endmod:x;
  if(mpz_fdiv_ui(z.get_mpz_t(),pow3(i+2))/pow3(i+1)==2)continue;
  ++n;visit(i+1,r+a*pow3(i),z,inv,t,ct);
 }
 need(n==2);
}
int main(int argc,char**argv){
 setup();roots(0,0,base0);need(jobs.size()==N);
 U from=argc>1?stoul(argv[1]):0,to=argc>2?stoul(argv[2]):N;
 need(from<to&&to<=N);
 cout<<"offset 3^45 width "<<L<<" jobs ["<<from<<","<<to<<")"<<endl;
 Count all;U done=0;
 #pragma omp parallel
 {
  Table tab;
  #pragma omp for schedule(dynamic,4)
  for(U i=from;i<to;i++){
   Count c;
   U inv=inverse(small(jobs[i].x*step%M))%M;
   tab.build(inv);visit(j, jobs[i].r,jobs[i].x,inv,tab,c);
   need(c.bases==(1u<<(m-j)));
   #pragma omp critical
   {
    all.add(c);++done;if(done%4096==0)cerr<<done<<" jobs done"<<endl;
   }
  }
 }
 need(all.bases==(to-from)*(1UL<<(m-j)));
 cout<<"bases "<<all.bases<<" bucket entries "<<all.boxes<<" passed first "<<all.test2<<" passed second "<<all.test3<<" exact tests "<<all.exact<<"\nPASS"<<endl;
}
