#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
int L, Lt;
int run(unsigned char *cov){
  static unsigned char c[8192]; memcpy(c,cov,L);
  int levels=0; while((1<<levels) < Lt) levels++;
  static int d[8192];
  for(int p=0;p<levels;p++){
    int rho=1<<p; int n=0;
    for(int v=0;v<L;v++){ if(c[v]^c[(v-1+L)%L]) d[n++]=v; }
    if(n==0) break;
    int start=-1;
    for(int i=0;i<n;i++){ int prev=d[(i-1+n)%n]; int g=(d[i]-prev+L)%L; if(g>rho){start=i;break;} }
    if(start<0) continue;
    int i=0;
    while(i<n){
      int j=i;
      while(j+1<n){ int a=d[(start+j)%n], b=d[(start+j+1)%n]; if(((b-a+L)%L)<=rho) j++; else break; }
      int cnt=j-i+1; int first=d[(start+i)%n], last=d[(start+j)%n]; int diam=(last-first+L)%L;
      if(cnt%2==0 && diam<=Lt){
        for(int k=i;k<=j;k+=2){ int a=d[(start+k)%n], b=d[(start+k+1)%n]; for(int e=a; e!=b; e=(e+1)%L) c[e]^=1; }
      }
      i=j+1;
    }
  }
  int n=0; for(int v=0;v<L;v++){ if(c[v]^c[(v-1+L)%L]) n++; }
  if(n) return 1;
  return c[0];
}
int main(int argc,char**argv){
  L=atoi(argv[1]); Lt=L/3; long iters=atol(argv[2]); int seed=atoi(argv[3]); srand(seed);
  int rmax=1; while(rmax*2<Lt) rmax*=2; // largest rho used
  unsigned char cur[8192], best[8192], tmp[8192];
  memset(cur,0,L); for(int i=0;i<rmax+1;i++) cur[i]=1; // solid string of length rmax+1 fails
  if(!run(cur)){ printf("init not failing\n"); return 0; }
  int cw=rmax+1, bw=cw; memcpy(best,cur,L);
  double T=1.0;
  for(long it=0;it<iters;it++){
    memcpy(tmp,cur,L);
    int r=rand()%4;
    if(r==0){ int e; do{e=rand()%L;}while(!tmp[e]); tmp[e]=0; }
    else if(r==1){ int e; do{e=rand()%L;}while(!tmp[e]); tmp[e]=0; int f=(e+(rand()%7)-3+L)%L; tmp[f]=1; }
    else if(r==2){ int e=rand()%L; tmp[e]^=1; }
    else { // remove one and add one anywhere near support
      int e; do{e=rand()%L;}while(!tmp[e]); tmp[e]=0; int f; do{f=rand()%L;}while(tmp[f]); tmp[f]=1; }
    int w=0; for(int i=0;i<L;i++) w+=tmp[i];
    if(w==0) continue;
    if(!run(tmp)) continue;
    if(w<=cw || exp((cw-w)/T) > (double)rand()/RAND_MAX){ memcpy(cur,tmp,L); cw=w; if(w<bw){bw=w; memcpy(best,tmp,L);} }
    T*=0.9999995; if(T<0.05) T=0.05;
  }
  printf("L=%d Lt=%d rmax=%d best=%d :",L,Lt,rmax,bw);
  int prev=-1; for(int i=0;i<L;i++) if(best[i]) printf(" %d",i); printf("\n");
}
