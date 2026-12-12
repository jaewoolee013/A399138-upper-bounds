// Second enumeration: A and C first, then B, then D. No transposition bit hacks.
#include <cstdio>
#include <cstdint>
#include <cassert>
#include <vector>
#include <set>
#include <array>
#include <algorithm>
using namespace std;
using Mask=uint64_t;
constexpr int n=79968,words=(n+63)/64;
using Points=array<int,15>;
Points points[n];
alignas(64) Mask matches[8][256][words];
int capacity[256];
Mask projected(int x,int y,int d){
 if(x<0||y<0||x%d||y%d||x>=8*d||y>=8*d)return 0;
 return Mask(1)<<(x/d+8*(y/d));
}
bool enough(Mask m){
 int s=0;
 for(int j=0;j<8;j++){s+=capacity[(m>>(8*j))&255];if(s>1)return false;}
 return true;
}
template<class Action> void compatible(Mask m,Action act){
 const Mask *row[8];
 for(int j=0;j<8;j++)row[j]=matches[j][(m>>(8*j))&255];
 for(int w=0;w<words;w+=8){
  alignas(64) Mask group[8]={};
  int stop=min(8,words-w);
  for(int t=0;t<stop;t++){
   int k=w+t;
   group[t]=row[0][k]&row[1][k]&row[2][k]&row[3][k]&row[4][k]&row[5][k]&row[6][k]&row[7][k];
  }
  for(int t=0;t<stop;t++)while(group[t]){
   act((w+t)*64+__builtin_ctzll(group[t]));
   group[t]&=group[t]-1;
  }
 }
}
int main(){
 set<Mask> used;
 vector<int> seeds;
 for(int j=0;j<256;j++)capacity[j]=max(0,__builtin_popcount(j)-6);
 for(int i=0;i<n;i++){
  int k=0; Mask m=0;
  for(int y=0;y<8;y++){
   int r;if(scanf("%d",&r)!=1)return 2;
   m|=Mask(r)<<(8*y);
   for(int x=0;x<8;x++)if((r>>x)&1)points[i].at(k++)=8*y+x;
   for(int b=0;b<256;b++)if(!(b&r))matches[y][b][i/64]|=Mask(1)<<(i%64);
  }
  assert(k==15);
  if(used.count(m))continue;
  seeds.push_back(i);
  for(int f:{1,-1})for(int g:{1,-1})for(int swap:{0,1}){
   Mask v=0;
   for(int p:points[i]){
    int x=p%8,y=p/8;
    if(swap)std::swap(x,y);
    v|=projected(f==1?x:7-x,g==1?y:7-y,1);
   }
   used.insert(v);
  }
 }
 assert(used.size()==n && seeds.size()==10015);
 long long passed=0,tr=0,quad=0;
 #pragma omp parallel for reduction(+:passed,tr,quad) schedule(dynamic,2)
 for(int idx=0;idx<(int)seeds.size();idx++){
  int a=seeds[idx];
  struct Pair{Mask mid,other,d;};
  Pair tab[64]={};
  for(int p:points[a])for(int q=0;q<64;q++){
   int x=p%8,y=p/8,u=q%8,v=q/8;
   tab[q].mid|=projected(x+u,y+v,2);
   tab[q].other|=projected(y+v,x+u,2);
   tab[q].d|=projected(3*u-x,3*v-y,2);
  }
  for(int c=0;c<n;c++){
   Mask mid=0,other=0,d=0;
   for(int q:points[c]){mid|=tab[q].mid;other|=tab[q].other;d|=tab[q].d;}
   if(!enough(mid)||!enough(other)||!enough(d))continue;
   passed++;
   compatible(mid,[&](int b){
    tr++;
    Mask ban=d;
    for(int p:points[b]){
     int x=p%8,y=p/8;
     for(int q:points[c])ban|=projected(2*(q%8)-x,2*(q/8)-y,1);
     if(!enough(ban))return;
     for(int q:points[a])ban|=projected(3*x-2*(q%8),3*y-2*(q/8),1);
     if(!enough(ban))return;
    }
    compatible(ban,[&](int e){quad++;printf("found %d %d %d %d\n",a,b,c,e);});
   });
  }
 }
 printf("A,C pairs %lld, passed %lld, ABC %lld, ABCD %lld\n",1LL*n*seeds.size(),passed,tr,quad);
 return quad?1:0;
}
