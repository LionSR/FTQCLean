#include <stdlib.h>
// read codes: each line: k then k generators as two 24-bit ints (x z); print min weight (stop early if < D)
#include <stdio.h>
#include <stdint.h>
int main(int argc,char**argv){int D=atoi(argv[1]);int k;unsigned long long cnt=0,good=0;
 while(scanf("%d",&k)==1){uint32_t gx[64],gz[64];for(int i=0;i<k;i++)scanf("%u %u",&gx[i],&gz[i]);
  uint32_t x=0,z=0;int mn=99;
  for(uint64_t c=1;c<(1ULL<<k);c++){int b=__builtin_ctzll(c);x^=gx[b];z^=gz[b];int w=__builtin_popcount(x|z);if(w<mn){mn=w;if(mn<D)break;}}
  cnt++; if(mn>=D){good++;printf("GOOD %d\n",mn);for(int i=0;i<k;i++)printf("%u %u\n",gx[i],gz[i]);fflush(stdout);}
 }
 fprintf(stderr,"codes %llu good %llu\n",cnt,good);}
