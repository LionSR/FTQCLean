#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int mulT[1024][1024], conjT[1024], invT[1024], liftT[1024];
static int reduce(int a){for(int d=20;d>=10;d--) if(a>>d&1) a^=0x7FF<<(d-10);return a;}
static int pmul(int a,int b){int r=0;for(int i=0;i<10;i++) if(b>>i&1) r^=a<<i; return reduce(r);}
static int cyc11(int a){ while(a>>11) a=(a&0x7FF)^(a>>11); return a;}
static uint8_t *seen;
int main(){
  for(int a=0;a<1024;a++)for(int b=0;b<1024;b++)mulT[a][b]=pmul(a,b);
  for(int a=1;a<1024;a++)for(int b=1;b<1024;b++) if(mulT[a][b]==1) invT[a]=b;
  for(int t=0;t<1024;t++){int r=0;for(int i=0;i<10;i++) if(t>>i&1) r^=1<<((11-i)%11); r=cyc11(r); if(r>>10&1) r^=0x7FF; conjT[t]=r&0x3FF;}
  for(int t=0;t<1024;t++){int r=0;for(int i=0;i<10;i++) if(t>>i&1) r^=cyc11(0x7FE<<i); liftT[t]=cyc11(r);}
  int sub[64],ns=0; for(int t=0;t<1024;t++) if(conjT[t]==t) sub[ns++]=t;
  // hash set of canonical RREF: 2x4 over F encoded in 80 bits -> use open addressing table of size 2^25
  size_t TS=1u<<25; uint64_t *H1=calloc(TS,8); uint32_t *H2=calloc(TS,4); uint8_t *U=calloc(TS,1); long distinct=0;
  int TT[3][4]={{1,0,0,1},{0,1,1,0},{1,1,1,0}};
  // also track max d(E) over all
  int maxd=0;
  for(int c1=0;c1<3;c1++)for(int c2=0;c2<3;c2++)
  for(int ia=0;ia<ns;ia++)for(int ig=0;ig<ns;ig++)for(int be=0;be<1024;be++){
    int al=sub[ia],ga=sub[ig],bb=conjT[be];
    // rows in coords (x1,x2,z1,z2): r1=(1,0,al,be), r2=(0,1,bb,ga) ; apply T per cycle j to (x_j,z_j)
    int R[2][4]={{1,0,al,be},{0,1,bb,ga}};
    int S[2][4];
    for(int r=0;r<2;r++){int *T=TT[c1]; S[r][0]=(T[0]?R[r][0]:0)^(T[1]?R[r][2]:0); S[r][2]=(T[2]?R[r][0]:0)^(T[3]?R[r][2]:0);
      T=TT[c2]; S[r][1]=(T[0]?R[r][1]:0)^(T[1]?R[r][3]:0); S[r][3]=(T[2]?R[r][1]:0)^(T[3]?R[r][3]:0);}
    // RREF over F
    int row=0; for(int col=0;col<4&&row<2;col++){int p=-1;for(int r=row;r<2;r++) if(S[r][col]){p=r;break;} if(p<0) continue;
      if(p!=row) for(int k=0;k<4;k++){int t=S[p][k];S[p][k]=S[row][k];S[row][k]=t;}
      int iv=invT[S[row][col]]; for(int k=0;k<4;k++) S[row][k]=mulT[S[row][k]][iv];
      for(int r=0;r<2;r++) if(r!=row&&S[r][col]){int f=S[r][col]; for(int k=0;k<4;k++) S[r][k]^=mulT[f][S[row][k]];}
      row++;}
    uint64_t key1=0; for(int k=0;k<4;k++) key1=(key1<<10)|S[0][k]; for(int k=0;k<2;k++) key1=(key1<<10)|S[1][k];
    uint32_t key2=(S[1][2]<<10)|S[1][3];
    uint64_t h=(key1*0x9E3779B97F4A7C15ULL ^ key2*0xC2B2AE3D27D4EB4FULL)>>39;
    while(U[h]){ if(H1[h]==key1&&H2[h]==key2) break; h=(h+1)&(TS-1);} 
    if(!U[h]){U[h]=1;H1[h]=key1;H2[h]=key2;distinct++;}
  }
  printf("distinct isotropic subspaces covered: %ld (expected 1081377)\n",distinct);
}
