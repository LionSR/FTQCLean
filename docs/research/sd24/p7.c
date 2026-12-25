// p=7, c=3 cycles: coords 0-6,7-13,14-20 ; E1 in V_g (F8^6: x1,x2,x3,z1,z2,z3), E2 = V_g* ∩ E1^perp
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int D; static int fm[8][8]; static int L1[8],L2[8];
static int pm(int a,int b){int r=0;for(int i=0;i<3;i++) if(b>>i&1) r^=a<<i; for(int d=4;d>=3;d--) if(r>>d&1) r^=0xB<<(d-3); return r;}
static int cyc7(int a){while(a>>7) a=(a&0x7F)^(a>>7);return a;}
static int pmul(int a,int b){int r=0;for(int i=0;b>>i;i++) if(b>>i&1) r^=a<<i;return r;}
typedef struct {uint32_t x,z;} W;
static W V2[18]; static long surv=0,tested=0; static FILE*out;
static inline int symp(W a,W b){return (__builtin_popcount(a.x&b.z)+__builtin_popcount(a.z&b.x))&1;}
static W wordOf(int *v,int *L){W w={0,0};for(int j=0;j<3;j++){w.x|=L[v[j]]<<(7*j);w.z|=L[v[3+j]]<<(7*j);}return w;}
static void check(int k,int B[6][6]){
  tested++;
  W g[18]; int n=0;
  for(int i=0;i<k;i++) for(int l=1;l<8;l<<=1){int v[6];for(int c=0;c<6;c++) v[c]=fm[l][B[i][c]]; g[n++]=wordOf(v,L1);}
  // E2: kernel of 3k x 18 matrix
  uint32_t rows[18]; int nr=3*k;
  for(int i=0;i<nr;i++){uint32_t r=0;for(int j=0;j<18;j++) if(symp(V2[j],g[i])) r|=1u<<j; rows[i]=r;}
  // gaussian elimination to find kernel
  int piv[18]; int rank=0; uint32_t R[18];
  for(int i=0;i<nr;i++){uint32_t r=rows[i]; for(int t=0;t<rank;t++) if(r>>piv[t]&1) r^=R[t]; if(r){int p=31-__builtin_clz(r); for(int t=0;t<rank;t++) if(R[t]>>p&1) R[t]^=r; R[rank]=r;piv[rank]=p;rank++;}}
  int ispiv[18]={0}; for(int t=0;t<rank;t++) ispiv[piv[t]]=1;
  for(int f=0;f<18;f++) if(!ispiv[f]){ uint32_t c=1u<<f; for(int t=0;t<rank;t++) if(R[t]>>f&1) c|=1u<<piv[t];
     W w={0,0}; for(int j=0;j<18;j++) if(c>>j&1){w.x^=V2[j].x;w.z^=V2[j].z;} g[n++]=w;}
  if(n!=18){fprintf(stderr,"dim error %d\n",n);exit(1);}
  // min distance via gray code
  W cur={0,0};
  for(uint32_t c=1;c<(1u<<18);c++){int b=__builtin_ctz(c);cur.x^=g[b].x;cur.z^=g[b].z; if(__builtin_popcount(cur.x|cur.z)<D) return;}
  surv++; fprintf(out,"%d",k); for(int i=0;i<18;i++) fprintf(out," %u %u",g[i].x,g[i].z); fprintf(out,"\n"); fflush(out);
}
// enumerate RREF k x 6 matrices over F8
static int B[6][6];
static void rec_fill(int k,int *pivs,int pos){ // pos indexes free entries
  // collect free positions
  static int fr[36][2]; static int nf;
  if(pos==0){nf=0; for(int i=0;i<k;i++) for(int c=pivs[i]+1;c<6;c++){int isp=0;for(int t=0;t<k;t++) if(pivs[t]==c) isp=1; if(!isp){fr[nf][0]=i;fr[nf][1]=c;nf++;}}
    for(int i=0;i<k;i++){for(int c=0;c<6;c++) B[i][c]=0; B[i][pivs[i]]=1;}}
  if(pos==nf){check(k,B);return;}
  for(int v=0;v<8;v++){B[fr[pos][0]][fr[pos][1]]=v; rec_fill(k,pivs,pos+1);}
  B[fr[pos][0]][fr[pos][1]]=0;
}
int main(int argc,char**argv){
  D=atoi(argv[1]); out=fopen(argv[2],"w");
  for(int a=0;a<8;a++)for(int b=0;b<8;b++) fm[a][b]=pm(a,b);
  // idempotents mod x^7-1 for g=x^3+x+1 (0xB) and g*=x^3+x^2+1 (0xD): find e with e^2=e, e*g==0 ... brute force
  int e1=-1,e2=-1;
  for(int e=1;e<128;e++){ if(cyc7(pmul(e,e))!=e) continue; // check e = 1 mod g, 0 mod (x+1)g*
     // e mod g: compute remainder
     int r=e; for(int d=6;d>=3;d--) if(r>>d&1) r^=0xB<<(d-3);
     int r2=e; for(int d=6;d>=3;d--) if(r2>>d&1) r2^=0xD<<(d-3);
     int par=__builtin_popcount(e)&1;
     if(r==1&&r2==0&&par==0) e1=e; if(r==0&&r2==1&&par==0) e2=e; }
  fprintf(stderr,"e1=%d e2=%d\n",e1,e2);
  for(int t=0;t<8;t++){L1[t]=cyc7(pmul(t,e1)); L2[t]=cyc7(pmul(t,e2));}
  // V_g* basis: for each of 6 positions, t in {1,x,x^2}
  int n=0; for(int pos=0;pos<6;pos++) for(int t=1;t<8;t<<=1){ W w={0,0}; int j=pos%3; if(pos<3) w.x=L2[t]<<(7*j); else w.z=L2[t]<<(7*j); V2[n++]=w;}
  for(int k=0;k<=6;k++){
    int pivs[6];
    // iterate pivot sets
    for(int m=0;m<64;m++){ if(__builtin_popcount(m)!=k) continue; int t=0; for(int c=0;c<6;c++) if(m>>c&1) pivs[t++]=c;
      if(k==0){check(0,B);continue;}
      rec_fill(k,pivs,0);}
    fprintf(stderr,"k=%d tested %ld surv %ld\n",k,tested,surv);
  }
}
