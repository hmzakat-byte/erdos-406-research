#include <gmpxx.h>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
#include <array>
using namespace std;
using u=uint64_t;
using wide=__uint128_t;
constexpr u pow3(int m){u x=1;while(m-->0)x*=3;return x;}
constexpr u P=pow3(37), L=pow3(11), MASK=(1<<16)-1;
const u cap=83130157078217ULL;
mpz_class largeP,highP;
mpz_class three(int m){mpz_class x; mpz_ui_pow_ui(x.get_mpz_t(),3,m);return x;}
struct Bounds{mpz_class lo,hi;};
Bounds mul(const Bounds& a,const Bounds& b){
    Bounds r;
    r.lo=a.lo*b.lo/largeP;
    r.hi=(a.hi*b.hi+largeP-1)/largeP;
    while(r.lo>=3*largeP){
        r.lo/=3;
        r.hi=(r.hi+2)/3;
    }
    assert(r.lo>=largeP && r.hi<=3*largeP);
    return r;
}
static u low[3][1<<16];
static mpz_class high[3][1<<16];
void tables(){
    largeP=three(120);
    highP=three(86);
    Bounds step={2*largeP,2*largeP};
    auto divisor1=three(120-37),divisor2=three(120-86);
    for(int j=0;j<3;j++){
        Bounds t={largeP,largeP};
        for(int i=0;i<1<<16;i++){
            assert(t.hi-t.lo<divisor2);
            mpz_class v=t.lo/divisor1;
            low[j][i]=v.get_ui();
            high[j][i]=t.lo/divisor2;
            t=mul(t,step);
        }
        step=t;
    }
}
bool good[L];
inline bool clean(u a){
    while(a){if(a%3==2)return false; a/=3;}
    return true;
}
inline bool clean32(u a){
    return good[a%L] && good[(a/L)%L] && good[a/(L*L)];
}
inline bool small(u n){
    u a=low[0][n&MASK],b=low[1][(n>>16)&MASK],c=low[2][n>>32];
    // Product mantissas rounded down, never normalizing upwards.
    wide x=wide(a)*b/P;
    u y=u(x*c/P); // x<9P, y<27P<2^64
    while(y>=3*P)y/=3;
    if(y+100>=3*P)return true;
    u lo=y/pow3(6),hi=(y+100)/pow3(6);
    return clean32(lo)||(lo!=hi && clean32(hi));
}
bool cleanbig(mpz_class x){
    while(x!=0){
        u v=mpz_tdiv_q_ui(x.get_mpz_t(),x.get_mpz_t(),L);
        if(!good[v])return false;
    }
    return true;
}
int last_bad[L];
int upper_length(const mpz_class& x){
    // Number of clean leading trits of an 81-trit positive integer.
    int result=0;
    for(char c:x.get_str(3)){if(c=='2') break; result++;}
    return result;
}
int big(u n){
    auto &a=high[0][n&MASK],&b=high[1][(n>>16)&MASK],&c=high[2][n>>32];
    mpz_class y=a*b/highP;
    y=y*c/highP;
    while(y>=3*highP)y/=3;
    if(y+100>=3*highP)return 81;
    mpz_class lo=y/pow3(6),hi=(y+100)/pow3(6);
    if(lo==hi){
        // Count clean leading digits by dividing into groups of 11.
        int bad=0;
        for(int i=0;i<8;i++){
            u val=mpz_tdiv_q_ui(lo.get_mpz_t(),lo.get_mpz_t(),L);
            if(!good[val])bad=11*i+last_bad[val];
        }
        return 81-bad;
    }
    return max(upper_length(lo),upper_length(hi));
}
int main(){
    static_assert(sizeof(unsigned long)>=8);
    u q,p,inv;
    cin>>q>>p>>inv;
    assert(q==cap && p==52449289519716ULL && wide(inv)*p%q==1 && inv<q);
    tables();
    vector<u> tail;
    for(u i=0;i<L;i++){
        good[i]=clean(i);
        for(u v=i,j=1;v;v/=3,++j)if(v%3==2)last_bad[i]=j;
    }
    for(u i=0;i<pow3(14);i++)if(clean(i))tail.push_back(i);
    assert(tail.size()==16384);
    for(u n=0;n<400;n++){
        mpz_class x=mpz_class(1)<<n;
        auto h=(x.get_str(3).size()-1)/2;
        if(cleanbig(x/three(h))) cout<<"short upper half clean "<<n<<'\n';
    }
    u checked=0,hits=0,finals=0;
    vector<array<u,2>> intervals(32768);
    for(auto &entry:intervals){cin>>entry[0]>>entry[1];assert(cin);}
    #pragma omp parallel for reduction(+:checked,hits,finals) schedule(dynamic,16)
    for(int r=0;r<32768;r++){
        u base,v;
        base=intervals[r][0];v=intervals[r][1];
        assert(base<q && v<(2ULL<<28));
        for(u z:tail){
            u j=base+((v*z)>>28);
            u n=wide(j)*inv%q;
            for(int off=0;off<4;off++){
                if(n>=400){
                    checked++;
                    if(small(n)){
                        hits++;
                        int m=big(n);
                        if(m>=68){
                            if(m==81) finals++;
                            #pragma omp critical
                            cout<<"candidate "<<n<<" "<<m<<endl;
                        }
                    }
                }
                n+=inv;
                if(n>=q)n-=q;
            }
        }
    }
    cout<<"exclusive upper limit "<<q<<"\nvisits "<<checked<<"\nfirst filter survivors "<<hits<<"\nfinal survivors "<<finals<<endl;
}
