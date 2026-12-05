/* Separate joint scan. Only low 46 and leading 24 trits enter this filter.
   Run factors.py before compilation. C11, GCC or Clang. */
extern int printf(const char*,...);
extern int atoi(const char*);
extern void abort(void);
typedef unsigned long long U;
typedef __uint128_t V;
typedef unsigned I;
typedef struct {U a,b,m;} Z;
#include "factors.h"
#define Q 94143178827ULL /* 3^23 */
#define S 150094635296999121ULL /* 3^36 */
#define B 531441ULL /* 3^12 */
#define LIMIT 14348907ULL /* 3^15 */
#define NB 6561
#define CK(x) do{if(!(x))abort();}while(0)
static U powers[24],hi0[2187],hi1[6561],count,matched,passed;
static I words[4096],job,jobs;
static unsigned char clean[B];
static inline U mant(U x,U y){
 V t=(V)x*y;
 return t>=3*(V)S*S?t/(3*S):t/S;
}
static Z mul(Z x,Z y){
 V t=(V)x.a*y.a;
 return (Z){t%Q,((V)x.b*y.a+(V)y.b*x.a+t/Q)%Q,mant(x.m,y.m)};
}
static U chunk(I i,U v){
 U x=S;
 while(v){x=mant(x,fac[i++][v%3].m);v/=3;}
 return x;
}
static int ok(U v){return clean[v%B]&&clean[v/B];}
static void check(U r,U u,U m){
 matched++;
 U z=mant(mant(m,hi0[u%2187]),hi1[u/2187]);
 U t=z/(S/Q); /* first 24 trits, incl leading digit */
 if(t+1==3*Q||ok(t)||ok(t+1)){passed++;printf("pair %llu %llu\n",r,u);}
}
static I start[NB+1],cur[NB];
static U table[4096];
/* Invert by the extended Euclidean algorithm. Coefficients reduced mod Q. */
static U inverse(U a){
 U b=Q,x=1,y=0,orig=a;
 while(b){U q=a/b,r=a%b,t=(x+Q-(V)q*y%Q)%Q;a=b;b=r;x=y;y=t;}
 CK(a==1&&(V)orig*x%Q==1);return x;
}
static U slope(Z x){return inverse((V)x.a*fac[22][1].b%Q);}
static void prepare(Z x){
 U v=slope(x)%B;
 for(I j=0;j<=NB;j++)start[j]=0;
 for(I j=0;j<4096;j++)start[words[j]*v%B/81+1]++;
 for(I j=0;j<NB;j++){start[j+1]+=start[j];cur[j]=start[j];}
 for(I j=0;j<4096;j++){U w=words[j]*v%B;table[cur[w/81]++]=w*(B/3);}
 CK(start[NB]==4096);
}
static void leaf(Z x,U r){
 count++;
 U a=slope(x),v=(V)x.b*a%Q;
 for(I i=0;i<2048;i++){
  U low=(v+Q-(V)words[i]*a%Q)%Q;
  I first=low/LIMIT,last=((low+LIMIT-1)%Q)/LIMIT;
  for(I b=first;;b=(b+1)%NB){
   for(I j=start[b];j<start[b+1];j++){
    U u=(table[j]+Q-low)%Q;
    if(u<LIMIT)check(r,u,x.m);
   }
   if(b==last)break;
  }
 }
}
static void descend(int d,U r,Z x){
 if(d==12)prepare(x);
 if(d==23){leaf(x,r);return;}
 /* lift to the two allowed target digits directly */
 U old=x.a/powers[d]%3;
 U jump=fac[d-1][1].a/powers[d]%3;
 CK(jump==1);
 for(I digit=0;digit<2;digit++){
  U t=(digit+3-old)%3;
  Z y=mul(x,fac[d-1][t]);
  CK(y.a/powers[d]%3==digit);
  if(d!=7||y.a%powers[8]%jobs==job)descend(d+1,r+t*powers[d-1],y);
 }
}
int main(int argc,char **argv){
 CK(argc==3);job=atoi(argv[1]);jobs=atoi(argv[2]);CK(job<jobs);
 powers[0]=1;for(I i=1;i<=23;i++)powers[i]=3*powers[i-1];
 CK(Q==powers[23]&&S==Q*B*3&&NB*LIMIT==Q&&fac[22][1].a==1&&seed.a%3==1);
 for(I i=0;i<4096;i++){words[i]=words[i/2]*3+(i%2);clean[words[i]]=1;}
 for(I i=0;i<2187;i++)hi0[i]=chunk(22,i);
 for(I i=0;i<6561;i++)hi1[i]=chunk(29,i);
 descend(1,0,seed);
 printf("end %u %u %llu %llu %llu\n",job,jobs,count,matched,passed);
}
