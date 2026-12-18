#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cassert>
#include <cstdint>
#include <algorithm>
using namespace std;
using i64=long long;
using u128=__uint128_t;
struct Row{i64 n,m,h,N,C,low,dis,floor2,smallest;};
Row check(long n,const string& trits){
 i64 m=trits.size(),h=0,p=1;while(p<=m/3){p*=3;h++;}
 i64 N=m-h+1,K=1LL<<h,q=N/K,r=N%K,low=K*q*(q-1)/2+q*r;
 vector<int> freq(p,0);i64 C=0,dis=0,w=0;
 for(int i=0;i<m;i++){
   w=3*w+(trits[i]-'0');
   if(w>=2*p)w-=2*p;else if(w>=p)w-=p;
   if(i>=h-1){C+=freq[w]++;dis+=(freq[w]==1);}
 }
 // Solve t(t-K) <= 2KC in integers. At most t starts contain clean words.
 i64 lo=0,hi=N+1;
 while(hi-lo>1){i64 a=(hi+lo)/2;if(a*(a-K)<=2*K*C)lo=a;else hi=a;}
 i64 floor2=(N-lo+h-1)/h;
 i64 smallest=m;
 for(char x='0';x<='2';x++)smallest=min<i64>(smallest,count(trits.begin(),trits.end(),x));
 assert(floor2<=smallest);
 return {n,m,h,N,C,low,dis,floor2,smallest};
}
void show(Row r){cout<<r.n<<' '<<r.m<<' '<<r.h<<' '<<r.N<<' '<<r.C<<' '<<r.low<<' '<<r.dis<<' '<<r.floor2<<' '<<r.smallest<<endl;}
int main(int argc,char**argv){
 int limit=argc>1?atoi(argv[1]):65536;assert(limit<=200000 && limit>=100);
 mpz_class y=1;
 cout<<"n m h starts equal_pairs binary_min distinct basic_bound minimum_frequency"<<endl;
 Row last{},last2{},last3{};
 int fail=0,fail2=0,fail3=0;
 for(int n=1;n<=limit;n++){
   y*=2;if(n<9)continue;
   auto r=check(n,y.get_str(3));
   if(r.C>=r.low){last=r;fail++;}
   if(r.dis<=(1LL<<r.h)){last2=r;fail2++;}
   if((u128)r.C*r.C*r.C>(u128)r.m*r.m*r.m*r.m){last3=r;fail3++;}
   if(n==24||n==80||n==806||n==2000||n==10000||n==limit)show(r);
 }
 cout<<"n=9.."<<limit<<" nonexclusions by pairs, by support, above m^(4/3): "<<fail<<' '<<fail2<<' '<<fail3<<endl;
 if(fail)show(last);if(fail2)show(last2);if(fail3)show(last3);
 for(long m:{59049L,531441L,4782969L}){
    mpz_class a,b;mpz_ui_pow_ui(a.get_mpz_t(),3,m-1);b=3*a;
    long n=mpz_sizeinbase(a.get_mpz_t(),2);
    if((n&1) && (mpz_class(1)<<(n+1))<b)n++;
    mpz_class z=mpz_class(1)<<n;
    assert(z>=a && z<b);
    auto r=check(n,z.get_str(3));assert(r.m==m);show(r);
 }
}
