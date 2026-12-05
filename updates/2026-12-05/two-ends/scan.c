/* Two-end verification for Erdos 406. C11, clang or gcc with uint128.
   scan job jobs. n=3^47+1+2(r+3^23 u), 0<=r<3^23, 0<=u<3^14.
   Report exactly those with the lowest 72 trits clean. */
extern int printf(const char*,...);
extern int atoi(const char*);
extern void abort(void);
typedef unsigned long long U;
typedef __uint128_t V;
typedef unsigned I;
#define CHECK(x) do{if(!(x))abort();}while(0)
#define B 531441ULL
#define Q (B*B)
#define BIN 9
#define NB 59049u
#define LIM (B*BIN)
#define NW 4096u
typedef struct {U a[6];} Z;
static Z one={{1}},p[24][3],step;
static U pow3[25],words[NW],vhi[NW];
static I cnt[NB+1],pos[NB],idx,job,jobs;
static unsigned char clean[B];
static U leaves,visits,hits,reported;
static Z mul(Z x,Z y){
 Z z={{0}};
 for(int i=0;i<6;i++)for(int j=0;i+j<6;j++)z.a[i+j]+=x.a[i]*y.a[j];
 for(int i=0;i<6;i++){if(i<5)z.a[i+1]+=z.a[i]/B;z.a[i]%=B;}return z;
}
static V slice(Z x,int a,int n){V r=0;while(n)r=r*B+x.a[a+--n];return r;}
static U inv(U a){
 U b=a%3;CHECK(b);
 for(int i=0;i<5;i++){U v=(V)a*b%Q;b=(V)b*(Q+2-v)%Q;}
 CHECK((V)a*b%Q==1);return b;
}
/* Upper 12 digits. Bucket the shift contribution, shared by all leaves
   with the same 12-trit prefix because their slopes agree modulo B. */
static void table(U a){
 a%=B;
 for(I i=0;i<=NB;i++)cnt[i]=0;
 for(I i=0;i<NW;i++){U v=words[i]*a%B;cnt[v/BIN+1]++;}
 for(I i=0;i<NB;i++){cnt[i+1]+=cnt[i];pos[i]=cnt[i];}
 for(I i=0;i<NW;i++){U v=words[i]*a%B;vhi[pos[v/BIN]++]=v*B;}
 CHECK(cnt[NB]==NW);
}
static U r0,quad;
static V base,slope;
static inline void testbin(U z,I b){
 for(I i=cnt[b];i<cnt[b+1];i++){
  U u=z+vhi[i];if(u>=Q)u-=Q;if(u>=LIM)continue;
  hits++;
  U w=((base+slope*u)/Q+(V)quad*(u<2?0:u*(u-1)/2))%Q;
  if(clean[w%B]&&clean[w/B]){reported++;printf("test %llu %llu\n",r0,u);}
 }
}
static inline void probe(U z){
 I b=(Q-z)/LIM;if(b==NB)b=0;
 testbin(z,b);testbin(z,b+1==NB?0:b+1);
}
/* Generate all 12-digit lower words by subset sums modulo Q. */
static void leaf(Z x,U r){
 leaves++;r0=r;
 Z y=mul(x,step);
 base=slice(x,2,4);slope=slice(y,0,4);
 quad=slice(mul(y,step),0,2);
 U a=inv(slope%Q);
 U z[NW];z[0]=(Q-(base%Q)*a%Q)%Q;
 for(I m=1;m<NW;m*=2){
  for(I i=0;i<m;i++){U v=z[i]+a;z[i+m]=v>=Q?v-Q:v;}
  a=a*3%Q;
 }
 visits+=NW;
 for(I i=0;i<NW;i++)probe(z[i]);
}
static void walk(int d,Z x,U r){
 if(d==12){if((idx++)%jobs!=job)return;table(inv(slice(mul(x,step),0,2)));}
 if(d==24){leaf(x,r);return;}
 for(int t=0;t<3;t++){
  Z y=mul(x,p[d-1][t]);int b=y.a[d/12]/pow3[d%12]%3;
  if(b!=2)walk(d+1,y,r+t*pow3[d-1]);
 }
}
int main(int argc,char**argv){
 CHECK(argc==3);job=atoi(argv[1]);jobs=atoi(argv[2]);CHECK(job<jobs);
 pow3[0]=1;for(int i=1;i<=24;i++)pow3[i]=3*pow3[i-1];
 CHECK(Q==pow3[24]&&LIM==pow3[14]&&NB*BIN==B);
 for(I i=0;i<NW;i++){words[i]=3*words[i>>1]+(i&1);clean[words[i]]=1;}
 Z x={{4}};for(int i=0;i<=23;i++){p[i][0]=one;p[i][1]=x;p[i][2]=mul(x,x);x=mul(x,p[i][2]);}
 x=p[23][1];CHECK(slice(x,0,2)==1);
 for(int i=0;i<4;i++)step.a[i]=x.a[i+2];
 /* Start from 2^(3^47+1) by 47 cubings and a doubling. */
 Z two={{2}};x=two;
 for(int i=0;i<47;i++)x=mul(x,mul(x,x));
 x=mul(x,two);CHECK(x.a[0]%3==1);
 walk(1,x,0);
 printf("done %u %u %u %llu %llu %llu %llu\n",job,jobs,idx,leaves,visits,hits,reported);
 return 0;
}
