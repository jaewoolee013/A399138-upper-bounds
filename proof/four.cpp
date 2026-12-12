#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
constexpr int N=79968, W=(N+63)/64;
struct Board{U m; unsigned char p[15];};
Board F[N];
U zero[8][256][W];
U images[64][64][5]; // midpoint, previous, next, two steps before, two after
U bit(int x,int y){return (unsigned)x<8 && (unsigned)y<8? U(1)<<(8*y+x):0;}
U trans(U x){
 U t=(x^(x>>7))&0x00aa00aa00aa00aaULL; x^=t^(t<<7);
 t=(x^(x>>14))&0x0000cccc0000ccccULL; x^=t^(t<<14);
 t=(x^(x>>28))&0x00000000f0f0f0f0ULL; return x^t^(t<<28);
}
bool rowOK(U ban){
 constexpr U a=0x0101010101010101ULL,b=a*128;
 U x=~ban;
 U occupied=(((x|b)-a)|x)&b;
 if(occupied!=b)return false;
 U rest=x&(x-a); // no byte is zero, so no borrow
 U multiple=(((rest|b)-a)|rest)&b;
 return __builtin_popcountll(multiple)>=7;
}
bool ok(U ban){return rowOK(ban)&&rowOK(trans(ban));}
template<class Fn> bool query(U m,Fn action){
 if(!ok(m))return false;
 const U *s[8];
 for(int j=0;j<8;j++)s[j]=zero[j][(m>>(8*j))&255];
 for(int j=0;j<W;j++){
  U x=s[0][j]&s[1][j]&s[2][j]&s[3][j]&s[4][j]&s[5][j]&s[6][j]&s[7][j];
  while(x){int k=64*j+__builtin_ctzll(x); if(action(k))return true;x&=x-1;}
 }
 return false;
}
U project(int a,int b,int idx){
 U m=0;for(int p:F[a].p)for(int q:F[b].p)m|=images[p][q][idx];return m;
}
#include <unordered_map>
using Table=unordered_map<uint32_t, vector<U>>;
Table views[3];
U boardRow(U m,int y){return (m>>(8*y))&255;}
bool transverse(U boards[4],int h){
 for(int ax=0;ax<2;ax++){
  int total=0;
  for(int j=0;j<8;j++){
   uint32_t key=0;
   for(int k=0;k<4;k++)key|=boardRow(ax?trans(boards[k]):boards[k],j)<<(8*k);
   auto iter=views[h].find(key);
   if(iter==views[h].end())total+=2;
   else total+=16-__builtin_popcountll(iter->second.front());
   if(total>9)return false;
  }
 }
 return true;
}
int main(int argc,char**argv){
 for(int p=0;p<64;p++)for(int q=0;q<64;q++){
  int x=p%8,y=p/8,u=q%8,v=q/8;
  auto &r=images[p][q];
  r[0]=((x+u)%2||(y+v)%2)?0:bit((x+u)/2,(y+v)/2);
  r[1]=bit(2*x-u,2*y-v);r[2]=bit(2*u-x,2*v-y);
  r[3]=bit(3*x-2*u,3*y-2*v);r[4]=bit(3*u-2*x,3*v-2*y);
 }
 vector<int> anchors;
 for(int i=0;i<N;i++){
  auto &f=F[i];int k=0;U orbit[8]={};
  for(int j=0;j<8;j++){
   int t; if(scanf("%d",&t)!=1)return 2;
   for(int l=0;l<256;l++)if(!(t&l))zero[j][l][i/64]|=U(1)<<(i%64);
   for(int x=0;x<8;x++)if(t>>x&1){
    assert(k<15);f.p[k++]=j*8+x;f.m|=bit(x,j);
    for(int g=0;g<8;g++){
     int a=g&1?7-x:x,b=g&2?7-j:j;
     orbit[g]|=g&4?bit(b,a):bit(a,b);
    }
   }
  }
  assert(k==15&&trans(f.m)==orbit[4]);
  if(f.m==*min_element(orbit,orbit+8))anchors.push_back(i);
 }
 printf("anchors %zu\n",anchors.size());fflush(stdout);
 int count=anchors.size(); if(argc>1)count=min(count,atoi(argv[1]));

 for(int i=0;i<380+N;i++){
  U m=0;
  if(i<380){
   for(int j=0;j<8;j++){
    int v;if(scanf("%d",&v)!=1)return 2;m|=U(v)<<(j*8);
   }
  }else m=F[i-380].m;
  for(int h=0;h<=2;h++)views[h][uint32_t(m>>(h*8))].push_back(m);
 }
 long long pass=0,triples=0,quad=0,leaves=0;
 #pragma omp parallel for schedule(dynamic,4) reduction(+:pass,triples,quad,leaves)
 for(int i=0;i<count;i++){
  int b=anchors[i];
  struct T{U left,right;}; T tab[64]={};
  for(int q=0;q<64;q++)for(int p:F[b].p){
   tab[q].left|=images[p][q][1];tab[q].right|=images[p][q][2];
  }
  for(int c=0;c<N;c++){
   U l=0,r=0;
   for(int q:F[c].p){l|=tab[q].left;r|=tab[q].right;}
   if(!ok(l)||!ok(r))continue;
   pass++;
   query(l,[&](int a){
    triples++;
    U endban=r|project(a,b,4);
    // C is two steps from A. D is three steps from A.
    for(int p:F[a].p)for(int q:F[c].p){
     int x=3*(q%8)-(p%8), y=3*(q/8)-(p/8);
     if(x%2==0&&y%2==0)endban|=bit(x/2,y/2);
    }
    query(endban,[&](int d){
     quad++;
     U boards[]={F[a].m,F[b].m,F[c].m,F[d].m};
     for(int h=0;h<=2;h++)if(transverse(boards,h)){
      leaves++;printf("survivor %d %d %d %d %d\n",h,a,b,c,d);
     }
     return false;
    });
    return false;
   });
  }
 }
 printf("tested %d x %d, pass %lld, triples %lld, quad %lld, leaves %lld\n",count,N,pass,triples,quad,leaves);
 return leaves?1:0;
}
