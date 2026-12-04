/* Exhaustive ternary check for powers of two. See README.md for coverage,
   provenance and replay. Requires unsigned 128-bit arithmetic. */
extern int printf(const char*,...);
extern int atoi(const char*);
extern void exit(int);
typedef unsigned long long U;
typedef __uint128_t V;
typedef unsigned I;
typedef unsigned char byte;
#define CHECK(x) do{if(!(x)){printf("FAIL line %d\n",__LINE__);exit(1);}}while(0)
#define N (1u<<17)
#define B 59049ULL        /* 3^10 */
#define M 387420489ULL    /* 3^18 */
#define R (B*M)           /* 3^28 */
#define STEP 7625597484987ULL /* 3^27 */
#define T 9842ULL         /* ceil(3^9/2) */
#define BIN 2187u
#define NB 177147u
#define NW (2*N)
#define F 18
#define K (1u<<F)
#define P 114
#define L 14
#define Q 4782969u        /* 3^14 */
_Static_assert(sizeof(I)==4 && sizeof(U)==8,"types");
typedef struct { I a[L]; } Z;   /* residue mod 3^196 */
static U p[40],words[NW],leaves,boxes,hits1,hits2,full,passed90;
static I cnt[NB+8],cur[NB],tmp[NW],val[NW*2],freq[197];
static byte mask11[K],mask12[K];
static Z fac[28][3],base,step,quad,cube,powtab[6][19683],one={{1}};
static U maxr,maxu;
static int maxk=-1,verbose;
static Z mul(Z x,Z y){
    U w[L]={0};
    for(int i=0;i<L;i++) for(int j=0;j<L-i;j++)
        w[i+j]+=(U)x.a[i]*y.a[j];
    for(int i=0;i<L;i++){
        if(i+1<L)w[i+1]+=w[i]/Q;
        x.a[i]=w[i]%Q;
    }
    return x;
}
static Z shift(Z x,int k){ /* multiply by Q^k */
    for(int i=L-1;i>=0;i--)x.a[i]=i>=k?x.a[i-k]:0;
    return x;
}
static Z drop(Z x){ /* floor division by Q^2 */
    for(int i=0;i<L;i++)x.a[i]=i+2<L?x.a[i+2]:0;
    return x;
}
static U low(Z x){return (x.a[0]+Q*(U)x.a[1])%R;}
static I trit(const Z *x,int i){return x->a[i/14]/p[i%14]%3;}
static U inv(U a){
    U b=a%3; CHECK(b);
    for(int i=0;i<6;i++){U v=(V)a*b%R; b=(V)b*(R+2-v)%R;}
    CHECK((V)a*b%R==1); return b;
}
/* Exact floor(2^bits * (x mod 3^h) / 3^h).
   Process from least significant chunks, each at most 7 trits. */
static inline V phase(const Z *x,int h,int bits){
    V t=0;
    for(int i=0;i<h;i+=7){
        I d=(i%14?x->a[i/14]/2187:x->a[i/14]%2187);
        U q=(i+7<=h?2187:p[h-i]);
        t=(t+((V)(d%q)<<bits))/q;
    }
    return t;
}
static void mask(int d,byte *ok){
    for(I w=0;w<(1u<<d);w++){
        U x=words[w];
        for(U u=x*K/p[d]+K-1;u<=(x+1)*K/p[d]+K;u++)
            ok[u%K]=1;
    }
}
static void setup(int multiple){
    p[0]=1;for(int i=1;i<40;i++)p[i]=3*p[i-1];
    CHECK(R==p[28]&&STEP==p[27]&&M==p[18]&&B==p[10]&&T==(p[9]+1)/2&&M==NB*(U)BIN&&Q==p[14]);
    for(I i=1;i<NW;i++)words[i]=3*words[i>>1]+(i&1);
    mask(11,mask11); mask(12,mask12);
    Z z={{4}};
    for(int i=0;i<=45;i++){
        Z zz=mul(z,z);
        if(i<=27){fac[i][0]=one;fac[i][1]=z;fac[i][2]=zz;}
        if(i<45)z=mul(zz,z);
    }
    base=one;for(int i=0;i<multiple;i++)base=mul(base,z);
    z=fac[27][1];CHECK(z.a[0]==1&&z.a[1]==0);
    step=drop(z);
    quad=shift(mul(step,step),2);
    cube=shift(mul(step,quad),2);
    z=fac[0][1];
    for(int i=0;i<6;i++){
        powtab[i][0]=one;
        for(int j=1;j<19683;j++)powtab[i][j]=mul(powtab[i][j-1],z);
        z=mul(powtab[i][19682],z);
    }
}
static void build(U a){
    for(I i=0;i<=NB;i++)cnt[i]=0;
    for(I i=0;i<NW;i++){U v=words[i]*a%M;tmp[i]=v;++cnt[v/BIN+1];}
    for(I i=0;i<NB;i++){cnt[i+1]+=cnt[i];cur[i]=cnt[i];}
    CHECK(cnt[NB]==NW);
    for(I i=0;i<NW;i++)val[cur[tmp[i]/BIN]++]=tmp[i];
    for(I i=1;i<=6;i++)cnt[NB+i]=NW+cnt[i];
    for(I i=0;i<cnt[6];i++)val[NW+i]=M+val[i];
}
static void exact(U r,U u){
    V s=(V)STEP*u+r;
    Z x=base;
    for(int i=0;i<6;i++){x=mul(x,powtab[i][s%19683]);s/=19683;}
    CHECK(s==0);
    int k=0;while(k<196&&trit(&x,k)!=2)++k;
    if(verbose||k==196)printf("candidate %llu %llu %d\n",r,u,k);
    CHECK(k<196 && k>=56);
    ++freq[k]; if(k>=90)++passed90;
    if(k>maxk){maxk=k;maxr=r;maxu=u;}
}
static void leaf(U r,Z x,U shared){
    ++leaves;
    Z a=drop(x),b=mul(x,step),c=mul(x,quad),d;
    U vInv=inv(low(b)); CHECK(vInv%M==shared);
    U z=(V)vInv*(R-low(a))%R;
    U a1=phase(&a,38,64),b1=phase(&b,38,64),c1=phase(&c,38,64);
    V a2=phase(&a,50,P),b2=phase(&b,50,P),c2=phase(&c,50,P);
    int ready=0;V a3=0,b3=0,c3=0,d3=0;
    for(I i=0;i<1024;i++){
        U y=(z+vInv*words[i])%R;
        U v=y%B,start=M-y/B;
        if(start==M)start=0;
        U f=a1+b1*v+c1*(v*(v-1)/2),g=b1*B;
        I bin=start/BIN,lo=cnt[bin],hi=cnt[bin+6];boxes+=hi-lo;
        for(I j=lo;j<hi;j++){
            U delta=(U)val[j]-start;
            if(!mask11[(f+g*delta)>>(64-F)]||delta>=T)continue;
            ++hits1;
            U u=v+B*delta,w=u*(u-1)/2;
            if(u>=p[19]/2 && (u>p[19]/2 || r>STEP/2))continue;
            if(!mask12[(I)((a2+b2*u+c2*w)>>(P-F))&(K-1)])continue;
            ++hits2;
            if(!ready){
                d=mul(x,cube);
                a3=phase(&a,62,P); b3=phase(&b,62,P);
                c3=phase(&c,62,P); d3=phase(&d,62,P); ready=1;
            }
            V h=u<3?0:(V)w*(u-2)/3;
            if(!mask12[(I)((a3+b3*u+c3*w+d3*h)>>(P-F))&(K-1)])continue;
            ++full;exact(r,u);
        }
    }
}
/* The kth exponent trit increments output trit k+1 by one. */
static void visit(int k,U r,Z x,U shared){
    if(k==27){leaf(r,x,shared);return;}
    int old=trit(&x,k+1);
    for(int wanted=0;wanted<2;wanted++){
        int j=(wanted+3-old)%3;
        Z y=j?mul(x,fac[k][j]):x;
        CHECK(trit(&y,k+1)==(I)wanted);
        visit(k+1,r+j*p[k],y,shared);
    }
}
static void job(I idx){
    U r=0; Z x=base;
    for(int k=0;k<17;k++){
        I wanted=(idx>>k)&1u;
        int j=(wanted+3-trit(&x,k+1))%3;
        x=mul(x,fac[k][j]); r+=j*p[k];
        CHECK(trit(&x,k+1)==wanted);
    }
    U shared=inv(low(mul(x,step)))%M;
    build(shared);visit(17,r,x,shared);
}
int main(int argc,char **argv){
    CHECK(argc>=3 && argc<=5);
    int a=atoi(argv[1]),b=atoi(argv[2]),mult=argc>3?atoi(argv[3]):3;
    CHECK(0<=a&&a<b&&b<=(int)N&&mult>=0);
    verbose=argc==5;setup(mult);
    for(int i=a;i<b;i++)job(i);
    CHECK(leaves==(U)(b-a)*1024);
    printf("PASS %d %d %d %llu %llu %llu %llu %llu %llu %d %llu %llu\n",
           mult,a,b,leaves,boxes,hits1,hits2,full,passed90,maxk,maxr,maxu);
    for(int k=0;k<196;k++)if(freq[k])printf("%d %u\n",k,freq[k]);
    return 0;
}
