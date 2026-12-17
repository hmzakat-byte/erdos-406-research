// Signed numerators, unrestricted input parity. Optional common denominator.
// Denominator one uses the identical traversal to stop.cpp.
// g=-2. GNU C++17, 64-bit Linux, GMP. Assertions are part of the proof.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <sstream>
#include <vector>
#include <array>
#include <cassert>
#include <omp.h>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
using I=long;
using W=__uint128_t;
constexpr U pw(int k){return k?3*pw(k-1):1;}
#ifndef DIVISOR
#define DIVISOR 1
#endif
constexpr int den=DIVISOR;
static_assert(den>=1 && den%3!=0);
constexpr int K=32,d=18,b=7,P=128;
constexpr U T=pw(K-d),F=pw(b),L=T/F,A=pw(12);
static_assert(sizeof(U)==8 && F*L==T);
Z p[2*P+5];
U sm[41],words[1<<19];unsigned char first2[A];
Z red(const Z&x,const Z&m){Z y;mpz_mod(y.get_mpz_t(),x.get_mpz_t(),m.get_mpz_t());return y;}
Z power(const Z&x,const Z&n,const Z&m){Z y;mpz_powm(y.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t(),m.get_mpz_t());return y;}
U inverse(U x,U m){Z y;int ok=mpz_invert(y.get_mpz_t(),Z(x).get_mpz_t(),Z(m).get_mpz_t());assert(ok);return y.get_ui();}
struct Result{
 int rel=0,gap=0;I rx=0,gx=0;
 void add(int v,I x){
  if(v>rel)rel=v,rx=x;
  if(v<=gap+1)return;
  U w=abs(x);
  int k=K;while(k>1 && w<sm[k-1])--k;
  if(v-k>gap)gap=v-k,gx=x;
 }
};
template<int q> struct Scan{
 static constexpr int c=q-b,N=d+q+q-1;
 static constexpr U Q=pw(q),B=Q/3,M=pw(c),bins=M/L;
 static_assert(c<=19 && q>=21 && q<=26);
 int a,r,R,shared,highest,stride;
 Z D,mod,H,fac[d][3],base,H2;
 U leaves=0,passed=0,second=0,late=0,invM;
 vector<int> head,link;
 vector<unsigned short> rem;
 Result all[P+1],early;U gH; Z unit;
 Scan(int a_,int r_):a(a_),r(r_),R(r+1),head(bins),link(1<<c),rem(1<<c){
  assert(R+d>=q);D=p[R];mod=p[R+N];
  shared=max(0,c-R);
  highest=R>=N?P:r;
  stride=a==-3?2:1;
  int ok=mpz_invert(unit.get_mpz_t(),Z(den).get_mpz_t(),p[P].get_mpz_t());
  assert(ok);
  Z step=power(-2,p[r]*unit,mod);
  base=power(-2,Z(a)-p[r+K]*unit,mod);
  for(int j=0;j<d;j++){
   fac[j][1]=step;fac[j][2]=red(step*step,mod);step=red(step*fac[j][2],mod);
  }
  H=(step-1)/p[R+d];
  assert(step==H*p[R+d]+1);
  H2=red(H,p[2*q-1]);
  gH=red(H*p[R+d-q],B).get_ui();
 }
 void longer(I x){
  late++;
  for(int rr=r;rr<=highest;rr+=stride){
   Z n=Z(a)+p[rr]*x*unit;
   Z y=power(-2,n,p[rr+1+P])/p[rr+1];
   int idx=0;
   while(idx<P){
    U u=mpz_tdiv_q_ui(y.get_mpz_t(),y.get_mpz_t(),A);
    int h=first2[u];
    idx+=h;if(h<12)break;
   }
   assert(idx>=N && idx<P);
   all[rr].add(idx+1,x);
  }
 }
 inline void judge(U w,U j,U x1,U x2,U b0,U b1,U g){
  assert(w<2*T);passed++;
  U carry=U((x1+W(b0)*w)/Q);
  U z=U((x2+carry+W(b1)*w+W(g)*(w*(w-1)/2))%B);
  unsigned v=first2[z%A];
  if(v==12){second++; v+=first2[z/A%A];if(v==24)v+=first2[z/(A*A)];}
  I t=I(j+w*sm[d])-I(sm[K]);
  if(v>=q-1){longer(t);return;}
  early.add(d+q+1+v,t);
 }
 void leaf(U j,const Z& x){
  leaves++;
  Z a1=x/p[R+d],z=red(x*H2,p[2*q-1]);
  U x1=mpz_fdiv_ui(a1.get_mpz_t(),Q),x2=Z(a1/Q).get_ui();
  U b0=mpz_fdiv_ui(z.get_mpz_t(),Q),b1=Z(z/Q).get_ui();
  U g=W(b0)*gH%B;
  U I0=inverse(b0,Q);
  assert(I0%M==invM);
  U start=Q-W(I0)*x1%Q;
  for(unsigned i=0;i<(1<<b);i++){
   U y=(start+I0*words[i])%Q;
   U lo=y%F,goal=M-1-y/F;
   U bin=goal/L,eps=goal%L;
   for(int l=head[bin];l>=0;l=link[l])if(rem[l]>eps)
      judge(lo+F*(rem[l]-eps-1),j,x1,x2,b0,b1,g);
   if(++bin==bins)bin=0;
   for(int l=head[bin];l>=0;l=link[l])
      judge(lo+F*(rem[l]+L-eps-1),j,x1,x2,b0,b1,g);
   if(++bin==bins)bin=0;
   for(int l=head[bin];l>=0;l=link[l])if(rem[l]<=eps)
      judge(lo+F*(rem[l]+2*L-eps-1),j,x1,x2,b0,b1,g);
  }
 }
 void grow(int i,U j,const Z&x){
  if(i==shared){
   invM=inverse(mpz_fdiv_ui(x.get_mpz_t(),M)*mpz_fdiv_ui(H.get_mpz_t(),M)%M,M);
   fill(head.begin(),head.end(),-1);
   for(int l=0;l<(1<<c);l++){
    U z=invM*words[l]%M,cell=z/L;rem[l]=z%L;link[l]=head[cell];head[cell]=l;
   }
  }
  if(i==d){leaf(j,x);return;}
  int v=R+i<40 ? mpz_fdiv_ui(x.get_mpz_t(),sm[R+i+1])/sm[R+i] : mpz_fdiv_ui(Z(x/p[R+i]).get_mpz_t(),3);
  for(int h:{(v*den)%3,((v+2)*den)%3})if(i||h)grow(i+1,j+sm[i]*h,h?red(x*fac[i][h],mod):x);
 }
 string go(){
  grow(0,0,base);
  assert(leaves==1UL<<(d-1));
  assert(late>0 && all[r].rel>N);
  ostringstream out;
  for(int i=r;i<=highest;i+=stride){
   Result v=all[i];
   if(early.gap>v.gap)v.gap=early.gap,v.gx=early.gx;
   assert(v.rel>N);
   out<<a<<" "<<i<<" "<<q<<" "<<leaves<<" "<<passed<<" "<<second<<" "<<late<<" "<<v.rel<<" "<<v.rx<<" "<<v.gap<<" "<<v.gx<<"\n";
  }
  return out.str();
 }
};
template<int q>string run(int a,int r){
 if constexpr(q>21){if(r+d+1<q)return run<q-1>(a,r);}
 return Scan<q>(a,r).go();
}
int main(int argc,char**argv){
 p[0]=1;for(int i=1;i<=2*P+3;i++)p[i]=3*p[i-1];
 for(int i=0;i<=40;i++)sm[i]=p[i].get_ui();
 for(unsigned i=1;i<(1<<19);i++)words[i]=3*words[i/2]+(i%2);
 for(U i=0;i<A;i++){U x=i,k=0;while(k<12&&x%3!=2)x/=3,k++;first2[i]=k;}
 vector<pair<int,int>> jobs;
 for(int a:{0,2,8,-1,-3})for(int r=(a==8||a==-1?3:2);r<=(a==-3?69:68);r++)jobs.emplace_back(a,r);
 int lo=argc>1?atoi(argv[1]):0,hi=argc>2?atoi(argv[2]):int(jobs.size());
 assert(lo>=0&&hi<=int(jobs.size())&&lo<hi);
 #pragma omp parallel for schedule(dynamic)
 for(int i=lo;i<hi;i++){
  auto [a,r]=jobs[i];string out=run<26>(a,r);
  #pragma omp critical
  {cout<<out<<flush;}
 }
}
