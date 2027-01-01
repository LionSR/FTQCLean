// Exhaustive search over graph codes [[n,1]] (data graph from a file, reference neighbours, H pattern).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef struct { unsigned x, z; int p; } P;
static P mul(P a, P b){ P c; c.x=a.x^b.x; c.z=a.z^b.z; c.p=(a.p+b.p+2*__builtin_popcount(a.z&b.x))&3; return c; }
static int hs(P a){ int e=(a.p-__builtin_popcount(a.x&a.z))&3; if(e&1){fprintf(stderr,"nonherm\n");exit(1);} return e==0?1:-1; }
static P Hq(P a,int j){ unsigned xb=a.x>>j&1, zb=a.z>>j&1; a.x=(a.x&~(1u<<j))|(zb<<j); a.z=(a.z&~(1u<<j))|(xb<<j); a.p=(a.p+2*xb*zb)&3; return a; }
static void fwht(double*a,int len){ for(int h=1;h<len;h*=2) for(int i=0;i<len;i+=2*h) for(int j=i;j<i+h;j++){ double u=a[j],v=a[j+h]; a[j]=u+v; a[j+h]=u-v; } }
int n; double r0;
static void best(P*gens,P lx,P lz,double*bT,double*bH){
  int m=n-1, M=1<<m; P L[4]; L[0]=(P){0,0,0}; L[1]=lx; L[3]=lz; L[2]=mul((P){0,0,1},mul(lx,lz));
  static double c[4][1<<12]; static P g[1<<12]; double t=r0/sqrt(3.0);
  g[0]=(P){0,0,0};
  for(int a=1;a<M;a++){ int hb=31-__builtin_clz(a); g[a]=mul(g[a&~(1<<hb)],gens[hb]); }
  for(int l=0;l<4;l++) for(int a=0;a<M;a++){ P h=mul(g[a],L[l]); c[l][a]=hs(h)*pow(t,__builtin_popcount(h.x|h.z)); }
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
  n=atoi(argv[1]); r0=atof(argv[2]); FILE*f=fopen(argv[3],"r");
  int ne, E[64][2], gi=0; long cnt=0, cand=0; double mT=-9,mH=-9; int aT[3]={0},aH[3]={0};
  while(fscanf(f,"%d",&ne)==1){
    for(int e=0;e<ne;e++) if(fscanf(f,"%d %d",&E[e][0],&E[e][1])!=2) return 1;
    for(int nb=1;nb<(1<<n);nb++){
      unsigned adj[16]={0};
      for(int e=0;e<ne;e++){ int u=E[e][0]+1,v=E[e][1]+1; adj[u]|=1u<<v; adj[v]|=1u<<u; }
      for(int i=0;i<n;i++) if(nb>>i&1){ adj[0]|=1u<<(i+1); adj[i+1]|=1u; }
      P K[16]; for(int v=0;v<=n;v++){ K[v].x=1u<<v; K[v].z=adj[v]; K[v].p=0; }
      int vs=__builtin_ctz(adj[0]); P gens0[16]; int k=0;
      for(int v=1;v<=n;v++) if(!(adj[0]>>v&1)) gens0[k++]=K[v];
      for(int v=1;v<=n;v++) if((adj[0]>>v&1) && v!=vs) gens0[k++]=mul(K[v],K[vs]);
      P lx0=K[0], lz0=K[vs];
      #define DROP(Q) ((P){(Q).x>>1,(Q).z>>1,(Q).p})
      for(int hp=0;hp<(1<<n);hp++){
        P gens[16]; for(int i=0;i<k;i++) gens[i]=DROP(gens0[i]); P lx=DROP(lx0), lz=DROP(lz0);
        for(int j=0;j<n;j++) if(hp>>j&1){ for(int i=0;i<k;i++) gens[i]=Hq(gens[i],j); lx=Hq(lx,j); lz=Hq(lz,j); }
        double bT,bH; best(gens,lx,lz,&bT,&bH); cnt++;
        if(bT-r0>mT){mT=bT-r0;aT[0]=gi;aT[1]=nb;aT[2]=hp;}
        if(bH-1>mH){mH=bH-1;aH[0]=gi;aH[1]=nb;aH[2]=hp;}
        if(bT>r0+1e-9||bH>1+1e-9){ cand++; if(cand<10) printf("cand g%d nb%d hp%d rT=%.6f rH=%.6f\n",gi,nb,hp,bT,bH); }
      }
    }
    gi++;
  }
  printf("n %d r0 %.4f codes %ld candidates %ld best rT-r0 %.3g (g%d nb%d hp%d) best rH-1 %.4g (g%d nb%d hp%d)\n",n,r0,cnt,cand,mT,aT[0],aT[1],aT[2],mH,aH[0],aH[1],aH[2]);
}
