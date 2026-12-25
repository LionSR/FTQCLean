#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MAXI 4096
int CAP=1<<30;
typedef struct { int n; int *a; int len; int cost; } Blk; // a: 2n endpoints sorted (defects), starting at 0
// simulate defects list up to scale maxscale; return 1 if result is exactly [first,last]
static int D[1<<16], O[1<<16];
int solid(int *d, int n, int maxscale){
  memcpy(D,d,n*sizeof(int));
  int lo=d[0], hi=d[n-1];
  for(int rho=1; rho<=maxscale; rho*=2){
    int m=0, i=0;
    while(i<n){ int j=i; while(j+1<n && D[j+1]-D[j]<=rho) j++; if(((j-i+1)&1)) for(int k=i;k<=j;k++) O[m++]=D[k]; i=j+1; }
    memcpy(D,O,m*sizeof(int)); n=m;
    if(n==0) return 0;
  }
  return n==2 && D[0]==lo && D[1]==hi;
}
Blk front[100000]; int nf=0;
Blk all[2000000]; int na=0;
int cmpb(const void*x,const void*y){const Blk*a=x,*b=y; if(a->cost!=b->cost) return a->cost-b->cost; return b->len-a->len;}
static int buf[1<<16];
void addblk(int *d,int n){
  int *c=malloc(n*sizeof(int)); int s=d[0]; for(int i=0;i<n;i++) c[i]=d[i]-s;
  int cost=0; for(int i=0;i<n;i+=2) cost+=c[i+1]-c[i]; if(c[n-1]>CAP){free(c);return;}
  all[na].n=n; all[na].a=c; all[na].len=c[n-1]; all[na].cost=cost; na++;
}
void build_front(){
  qsort(all,na,sizeof(Blk),cmpb);
  nf=0; int best=-1;
  for(int i=0;i<na;i++){ if(all[i].len>best){ front[nf++]=all[i]; best=all[i].len; } }
}
int concat(int *out, Blk *X, int off){ // append X shifted by off, merging touching endpoints
  return 0;
}
int compose(int *out, Blk **bs, int *gaps, int k){
  int m=0, pos=0;
  for(int b=0;b<k;b++){
    if(b>0) pos+=gaps[b-1];
    for(int i=0;i<bs[b]->n;i++){ int x=bs[b]->a[i]+pos;
      if(m>0 && out[m-1]==x) m--; else out[m++]=x; }
    pos+=bs[b]->len;
  }
  return m;
}
int main(int argc,char**argv){
  int T=atoi(argv[1]);
  int base[2]; for(int l=1;l<=8;l++){ base[0]=0; base[1]=l; addblk(base,2);} 
  build_front();
  for(int t=0;t<T;t++){
    int rho=1<<t; CAP=12*rho+16;
    int gl[8], ng=0; int gs[]={rho, rho-1, rho/2+1, rho/2, (3*rho)/4}; for(int i=0;i<5;i++){ int g=gs[i]; if(g<1) continue; int dup=0; for(int j=0;j<ng;j++) if(gl[j]==g) dup=1; if(!dup) gl[ng++]=g; }
    int nf0=nf; static Blk F[100000]; memcpy(F,front,nf0*sizeof(Blk));
    for(int i=0;i<nf0;i++) for(int j=(i>3?i-3:0); j<nf0 && j<=i+3; j++){
      Blk *bs[3]; int gaps[2];
      for(int a=0;a<ng;a++){ bs[0]=&F[i]; bs[1]=&F[j]; gaps[0]=gl[a]; int n=compose(buf,bs,gaps,2); if(solid(buf,n,rho)) addblk(buf,n); }
      for(int z=0; z<nf0; z++){ if(F[z].len>rho) break; if(F[z].cost*2>F[i].cost+F[j].cost) break;
        for(int a=0;a<ng;a++) for(int b=0;b<ng;b++){ bs[0]=&F[i]; bs[1]=&F[z]; bs[2]=&F[j]; gaps[0]=gl[a]; gaps[1]=gl[b]; int n=compose(buf,bs,gaps,3); if(solid(buf,n,rho)) addblk(buf,n);} }
    }
    build_front();
    // prune all to front to save memory
    na=0; for(int i=0;i<nf;i++) all[na++]=front[i];
    printf("t=%d rho=%d nf=%d top:",t,rho,nf); for(int i=(nf>4?nf-4:0);i<nf;i++) printf(" (%d,%d)",front[i].cost,front[i].len); printf("\n"); fflush(stdout);
  }
  // report min cost for length >= 2^s+1
  for(int s=3;s<=T+2;s++){ int L=(1<<s)+1; int best=-1; for(int i=0;i<nf;i++) if(front[i].len>=L){best=front[i].cost;break;} printf("len>=%d cost %d exp %.3f\n",L,best, best>0?log(best)/log(L):0); }
}
