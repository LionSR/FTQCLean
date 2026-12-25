// 1D RG decoder on a cycle of length L: edges 0..L-1, edge i joins vertex i and i+1 (mod L).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int L, Lt;
// returns 1 if decoder fails
int run(unsigned char *cov){
  static unsigned char c[4096]; memcpy(c,cov,L);
  int levels=0; while((1<<levels) < Lt) levels++; // p = 0..clog2(Lt)-1
  for(int p=0;p<levels;p++){
    int rho=1<<p;
    int d[4096], n=0;
    for(int v=0;v<L;v++){ int a=c[v], b=c[(v-1+L)%L]; if(a^b) d[n++]=v; }
    if(n==0) break;
    // components on cycle: consecutive defects with gap<=rho
    // find a start: a defect whose gap from previous > rho
    int start=-1;
    for(int i=0;i<n;i++){ int prev=d[(i-1+n)%n]; int g=(d[i]-prev+L)%L; if(n==1) g=L; if(g>rho){start=i;break;} }
    if(start<0){ continue; } // all one component around the cycle: diameter > Lt, not neutral
    int i=0;
    while(i<n){
      int s=(start+i)%n; int j=i;
      while(j+1<n){ int a=d[(start+j)%n], b=d[(start+j+1)%n]; if(((b-a+L)%L)<=rho) j++; else break; }
      int cnt=j-i+1;
      int first=d[s], last=d[(start+j)%n]; int diam=(last-first+L)%L;
      if(cnt%2==0 && diam<=Lt){
        // toggle edges in [x1,x2),[x3,x4),...
        for(int k=i;k<=j;k+=2){ int a=d[(start+k)%n], b=d[(start+k+1)%n]; for(int e=a; e!=b; e=(e+1)%L) c[e]^=1; }
      }
      i=j+1;
    }
  }
  // failure: defects remain or odd winding
  int n=0; for(int v=0;v<L;v++){ if(c[v]^c[(v-1+L)%L]) n++; }
  if(n) return 1;
  // no defects: c is all 0 or all 1
  return c[0];
}
int main(int argc,char**argv){
  L=atoi(argv[1]); Lt=L/3; int K=atoi(argv[2]);
  // exhaustive over subsets of size k<=K containing edge 0 (rotation symmetry)
  unsigned char cov[4096];
  for(int k=1;k<=K;k++){
    int idx[64]; idx[0]=0; for(int i=1;i<k;i++) idx[i]=i;
    long found=0, total=0;
    while(1){
      memset(cov,0,L); for(int i=0;i<k;i++) cov[idx[i]]=1;
      total++;
      if(run(cov)){ found++; if(found<=3){ printf("k=%d fail:",k); for(int i=0;i<k;i++) printf(" %d",idx[i]); printf("\n"); } }
      // next combination of idx[1..k-1] from 1..L-1
      int i=k-1; while(i>=1 && idx[i]==L-1-(k-1-i)) i--; if(i<1) break; idx[i]++; for(int t=i+1;t<k;t++) idx[t]=idx[t-1]+1;
    }
    printf("L=%d Lt=%d k=%d total=%ld fails=%ld\n",L,Lt,k,total,found); fflush(stdout);
    if(found) break;
  }
}
