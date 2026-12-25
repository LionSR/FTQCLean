// p=5, c=4 cycles (coords 5j..5j+4), f=4 fixed. E = {(a, aA)} in chart, A Hermitian 4x4 over F16 (conj t->t^4),
// then per-cycle local transform T_j in {id, swap, (x,z)->(x^z,x)}.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int fm[16][16], conjT[16], liftT[16]; static int D; static int TT[3][4]={{1,0,0,1},{0,1,1,0},{1,1,1,0}};
static int red(int a){for(int d=7;d>=4;d--) if(a>>d&1) a^=0x1F<<(d-4); return a;}
static int pmul(int a,int b){int r=0;for(int i=0;i<4;i++) if(b>>i&1) r^=a<<i; return red(r);}
static int cyc5(int a){while(a>>5) a=(a&0x1F)^(a>>5); return a;}
static int A[4][4]; static int ch[4]; static long cnt[5], leaves=0; static FILE*out;
static inline int cycw(int j,int t,int u){ // weight on cycle j of (x=t,z=u) after T_j
  int x=liftT[t],z=liftT[u]; int *T=TT[ch[j]];
  int X=(T[0]?x:0)^(T[1]?z:0), Z=(T[2]?x:0)^(T[3]?z:0); return __builtin_popcount(X|Z);}
// check all words a with a_m != 0 and a_i=0 for i>m, using rows 0..m of A (full rows known up to col? need all cols)
// we fill A row by row: row m has entries A[m][m..3]; entries A[m][j] for j<m = conj(A[j][m]).
static int checkLevel(int m){
  int a[4]={0,0,0,0};
  int tot=1; for(int i=0;i<m;i++) tot*=16;
  for(int am=1;am<16;am++) for(int r=0;r<tot;r++){
    int rr=r; for(int i=0;i<m;i++){a[i]=rr&15;rr>>=4;} a[m]=am;
    int w=0;
    for(int j=0;j<4;j++){ int z=0; for(int i=0;i<=m;i++) if(a[i]) z^=fm[a[i]][A[i][j]];
      int x=(j<=m)?a[j]:0; w+=cycw(j,x,z);}
    if(w<D) return 0;
  }
  return 1;}
static int F4[4]; 
static void rec(int m){
  if(m==4){leaves++; fprintf(out,"%d %d %d %d",ch[0],ch[1],ch[2],ch[3]); for(int i=0;i<4;i++)for(int j=i;j<4;j++) fprintf(out," %d",A[i][j]); fprintf(out,"\n"); return;}
  // choose A[m][m] in F4 and A[m][j] for j>m in F16 ; A[m][j<m] = conj(A[j][m])
  for(int j=0;j<m;j++) A[m][j]=conjT[A[j][m]];
  int nfree=3-m; int tot=1; for(int k=0;k<nfree;k++) tot*=16;
  for(int d=0;d<4;d++){A[m][m]=F4[d];
    for(int r=0;r<tot;r++){int rr=r; for(int j=m+1;j<4;j++){A[m][j]=rr&15;rr>>=4;}
      if(m==0){int okc=1; for(int j=1;j<4;j++){int t=A[0][j],mn=t; for(int k=0;k<5;k++){t=fm[t][2]; if(t<mn) mn=t;} if(mn!=A[0][j]) okc=0;} if(!okc) continue;}
      if(checkLevel(m)){cnt[m]++; rec(m+1);} }}
}
int main(int argc,char**argv){
  D=atoi(argv[1]); out=fopen(argv[2],"w"); int c0=argc>3?atoi(argv[3]):-1; int c1=argc>4?atoi(argv[4]):81;
  for(int a=0;a<16;a++)for(int b=0;b<16;b++) fm[a][b]=pmul(a,b);
  for(int t=0;t<16;t++){conjT[t]=fm[fm[t][t]][fm[t][t]];} // t^4
  for(int t=0;t<16;t++){int r=0;for(int i=0;i<4;i++) if(t>>i&1) r^=cyc5(0x1E<<i); liftT[t]=cyc5(r);}
  int nf=0; for(int t=0;t<16;t++) if(conjT[t]==t) F4[nf++]=t; fprintf(stderr,"F4 size %d\n",nf);
  for(int c=(c0<0?0:c0);c<c1;c++){ int cc=c; for(int j=0;j<4;j++){ch[j]=cc%3;cc/=3;}
    rec(0); fprintf(stderr,"chart %d: lvl0 %ld lvl1 %ld lvl2 %ld lvl3 %ld leaves %ld\n",c,cnt[0],cnt[1],cnt[2],cnt[3],leaves); fflush(stderr);}
}
