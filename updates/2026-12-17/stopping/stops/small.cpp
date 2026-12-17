// Cover all short exponents by a single 23-level lift.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <gmpxx.h>
#include <cassert>
#include <iostream>
using namespace std;
using U=unsigned long;
using W=__uint128_t;
U p[41],step[24][3],totals[25],peak[25];
mpz_class bigmod;
void check(U s,U x,int m){
    totals[m]++;
    if(2*s<p[m-1]){
        s+=p[m-1];
        x=W(x)*step[m-1][1]%p[40];
    }
    U n=2*s;
    assert(p[m-1]<=n && n<p[m]);
    int k=0;
    while(k<40&&x%3!=2)x/=3,k++;
    if(k==40){
        mpz_class z;
        mpz_ui_pow_ui(z.get_mpz_t(),2,1);
        mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),n,bigmod.get_mpz_t());
        k=0;
        while(k<100 && mpz_tdiv_q_ui(z.get_mpz_t(),z.get_mpz_t(),3)!=2)k++;
    }
    assert(k>=m && k<4*m);
    if(k>int(peak[m]))peak[m]=k;
}
void visit(U s,U x,int i){
    if(i>=2)check(s,x,i+1);
    if(i==23)return;
    for(int t=0;t<3;t++){
        U z=W(x)*step[i][t]%p[40];
        if(z/p[i+1]%3!=2)visit(s+t*p[i],z,i+1);
    }
}
int main(){
    static_assert(sizeof(U)==8);
    mpz_ui_pow_ui(bigmod.get_mpz_t(),3,100);
    p[0]=1;for(int i=1;i<=40;i++)p[i]=3*p[i-1];
    U u=4;
    for(int i=0;i<24;i++){
        step[i][0]=1;step[i][1]=u;step[i][2]=W(u)*u%p[40];
        u=W(step[i][2])*u%p[40];
    }
    visit(0,1,0);
    for(int m=3;m<=24;m++){
        assert(totals[m]==1UL<<(m-1));cout<<m<<" "<<totals[m]<<" "<<peak[m]<<"\n";
    }
}
