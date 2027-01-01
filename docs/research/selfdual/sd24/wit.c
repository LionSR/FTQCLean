#include <stdio.h>
int main(){ unsigned long long c; unsigned long long X[22],Z[22];
 while(scanf("%llu",&c)==1){
  for(int i=0;i<22;i++) if(scanf("%llu %llu",&X[i],&Z[i])!=2) return 1;
  unsigned long long x=0,z=0; int best=99; unsigned long bg=0; unsigned long long bx=0,bz=0;
  for(unsigned long g=1; g<(1UL<<22); g++){ int b=__builtin_ctzl(g); x^=X[b]; z^=Z[b];
    int w=__builtin_popcountll(x|z); if(w<best){best=w; bg=g^(g>>1); bx=x; bz=z; if(w<=6) break;} }
  printf("%llu %lu %llu %llu %d\n",c,bg&2047,bx,bz,best);
 }
}
