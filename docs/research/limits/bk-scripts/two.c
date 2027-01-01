// Second step: graph codes on copies of a general input b (|bx|,|by|,|bz|), each qubit's axes permuted.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef struct { unsigned x, z; int p; } P;
static P mul(P a, P b){ P c; c.x=a.x^b.x; c.z=a.z^b.z; c.p=(a.p+b.p+2*__builtin_popcount(a.z&b.x))&3; return c; }
static int hs(P a){ int e=(a.p-__builtin_popcount(a.x&a.z))&3; if(e&1){fprintf(stderr,"nonherm\n");exit(1);} return e==0?1:-1; }
static void fwht(double*a,int len){ for(int h=1;h<len;h*=2) for(int i=0;i<len;i+=2*h) for(int j=i;j<i+h;j++){ double u=a[j],v=a[j+h]; a[j]=u+v; a[j+h]=u-v; } }
static const int PERM[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
int n; double coef[16][3];
static double term(P h){ double t=hs(h); for(int j=0;j<n;j++){ int xb=h.x>>j&1, zb=h.z>>j&1; if(!xb&&!zb) continue; int s= xb&&!zb?0:(xb&&zb?1:2); t*=coef[j][s]; } return t; }
static void best(P*gens,P lx,P lz,double*bT,double*bH){
  int m=n-1, M=1<<m; P L[4]; L[0]=(P){0,0,0}; L[1]=lx; L[3]=lz; L[2]=mul((P){0,0,1},mul(lx,lz));
  static double c[4][1<<12]; static P g[1<<12]; g[0]=(P){0,0,0};
  for(int a=1;a<M;a++){ int hb=31-__builtin_clz(a); g[a]=mul(g[a&~(1<<hb)],gens[hb]); }
  for(int l=0;l<4;l++) for(int a=0;a<M;a++) c[l][a]=term(mul(g[a],L[l]));
  for(int l=0;l<4;l++) fwht(c[l],M);
  double BT=-1,BH=-1;
  for(int s=0;s<M;s++){ double v1=fabs(c[1][s]/c[0][s]),v2=fabs(c[2][s]/c[0][s]),v3=fabs(c[3][s]/c[0][s]);
    double rT=(v1+v2+v3)/sqrt(3.0), rH=fmax(v1+v2,fmax(v1+v3,v2+v3));
    if(rT>BT) BT=rT;
    if(rH>BH) BH=rH;
  }
  *bT=BT; *bH=BH;
}
int main(int argc,char**argv){
  n=atoi(argv[1]); double r0=atof(argv[2]); FILE*fv=fopen(argv[4],"r"); double b[3]; int vi=0;
  double gT=-9,gH=-9; long cand=0, cnt=0;
  while(fscanf(fv,"%lf %lf %lf",&b[0],&b[1],&b[2])==3){
    FILE*f=fopen(argv[3],"r"); int ne,E[64][2];
    while(fscanf(f,"%d",&ne)==1){
      for(int e=0;e<ne;e++) if(fscanf(f,"%d %d",&E[e][0],&E[e][1])!=2) return 1;
      for(int nb=1;nb<(1<<n);nb++){
        unsigned adj[16]={0};
        for(int e=0;e<ne;e++){ int u=E[e][0]+1,v=E[e][1]+1; adj[u]|=1u<<v; adj[v]|=1u<<u; }
        for(int i=0;i<n;i++) if(nb>>i&1){ adj[0]|=1u<<(i+1); adj[i+1]|=1u; }
        P K[16]; for(int v=0;v<=n;v++){ K[v].x=1u<<v; K[v].z=adj[v]; K[v].p=0; }
        int vs=__builtin_ctz(adj[0]); P gens[16]; int k=0;
        for(int v=1;v<=n;v++) if(!(adj[0]>>v&1)) gens[k++]=K[v];
        for(int v=1;v<=n;v++) if((adj[0]>>v&1) && v!=vs) gens[k++]=mul(K[v],K[vs]);
        for(int i=0;i<k;i++){ gens[i].x>>=1; gens[i].z>>=1; }
        P lx=K[0], lz=K[vs]; lx.x>>=1; lx.z>>=1; lz.x>>=1; lz.z>>=1;
        int tot=1; for(int j=0;j<n;j++) tot*=6;
        for(int pp=0;pp<tot;pp++){
          int q=pp; for(int j=0;j<n;j++){ int pi=q%6; q/=6; for(int s=0;s<3;s++) coef[j][s]=b[PERM[pi][s]]; }
          double bT,bH; best(gens,lx,lz,&bT,&bH); cnt++;
          if(bT-r0>gT) gT=bT-r0;
          if(bH-1>gH) gH=bH-1;
          if(bT>r0+1e-9||bH>1+1e-9){ cand++; if(cand<6) printf("cand v%d nb%d pp%d rT=%.6f rH=%.6f\n",vi,nb,pp,bT,bH); }
        }
      }
    }
    fclose(f); vi++;
  }
  printf("n2 %d r0 %.4f inputs %d codes %ld candidates %ld best rT-r0 %.4g best rH-1 %.4g\n",n,r0,vi,cnt,cand,gT,gH);
}
