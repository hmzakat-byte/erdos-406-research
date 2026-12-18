// Graph search on differences. All computations use exact integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
using namespace std;
struct Witness {int h=-1;array<int,4> row={0,0,0,0};};
int main(int argc,char**argv){
 int lower=argc>1?atoi(argv[1]):3, upper=argc>2?atoi(argv[2]):14;
 assert(3<=lower && lower<=upper && upper<=16);
 cout<<"s | carries | first length guaranteeing <=3 (abstract / actual) | witness at actual minus one | first length forcing special triples"<<endl;
 for(int s=lower;s<=upper;s++){
 int Q=1<<s,M=Q/2;
 vector<int> B{0};vector<char> mark(M,0);mark[0]=1;
 for(size_t i=0;i<B.size();i++)for(int u:{0,Q}){
   int a=(B[i]+u)/3;
   if(!mark[a]){mark[a]=1;B.push_back(a);}
 }
 sort(B.begin(),B.end());
 int v=Q%3==1?(2*Q+1)/3:(Q+1)/3;assert((3*v)%Q==1);
 int P=Q/4;
 vector<vector<int>> orbit(M);
 // A difference x of incoming carries at column 0 evolves as 3^-t x, centered.
 for(int i=1;i<M;i++){
   int c=i;
   for(int t=0;t<=min(P,220);t++){
     orbit[i].push_back(c);
     c=(int)((1LL*c*v%Q+Q)%Q);if(c>=M)c-=Q;
   }
 }
 auto time=[&](int i,int j){
   // Time of first failure. P is a sentinel for a valid full orbit.
   // For the exceptional case the two numbers can be differences based
   // at either parity. Test whether any of the three is a center.
   int g=(i|j)&-(i|j);
   // Divide out g: exactly two incident differences at the center
   // are odd and their sum must be half the reduced modulus.
   if( (i+j==M && (i/g)%2 && (j/g)%2) ||
       (abs(j-2*i)==M && (i/g)%2 && ((j-i)/g)%2) ||
       (abs(i-2*j)==M && (j/g)%2 && ((j-i)/g)%2) )return P;
   for(int t=1;t<(int)orbit[i].size();++t)
     if(abs(orbit[i][t]-orbit[j][t])>=M)return t;
   cerr<<"increase orbit cap or check classification: "<<s<<' '<<i<<' '<<j<<endl;abort();
 };
 Witness abstract,actual;
 int worst=0;
 vector<vector<pair<int,int>>> G(M);
 vector<int> adj(M,-1);
 // Descending first vertex means all edges on the remaining two are known.
 for(int i=M-1;i>=1;i--){
   fill(adj.begin(),adj.end(),-1);
   for(int j=i+1;j<M;j++){
     int t=time(i,j);if(t<P)worst=max(worst,t);
     if(t>actual.h){adj[j]=t;G[i].emplace_back(j,t);}
   }
   for(auto [j,t]:G[i]){
     if(t<=actual.h)continue;
     for(auto [k,w]:G[j]){
       int z=min({t,w,adj[k]});
       if(z<=actual.h)continue;
       assert(z<P);
       if(abstract.h<z)abstract={z,{0,i,j,k}};
       for(int a:B){
         if(a+k>=M)break;
         if(mark[a+i] && mark[a+j] && mark[a+k]){
           actual={z,{a,a+i,a+j,a+k}};break;
         }
       }
     }
   }
 }
 cout<<s<<" | "<<B.size()<<" | "<<abstract.h<<" / "<<actual.h<<" |";
 for(int x:actual.row)cout<<' '<<x;
 cout<<" | "<<worst<<endl;
 }
}
