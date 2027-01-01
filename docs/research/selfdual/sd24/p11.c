// p=11, c=2 cycles (coords 0..10, 11..21), f=2 fixed (22,23).
// Field F=F2[x]/Phi11, Phi11=1+x+..+x^10. Elements: 10-bit polys.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int mulT[1024][1024]; static int conjT[1024]; static int liftT[1024];
static int reduce(int a){ // reduce poly (up to deg 20) mod Phi11
  for(int d=20;d>=10;d--) if(a>>d&1) a^=0x7FF<<(d-10);
  return a;}
static int pmul(int a,int b){int r=0;for(int i=0;i<10;i++) if(b>>i&1) r^=a<<i; return reduce(r);}
static int cyc11(int a){ while(a>>11) a=(a&0x7FF)^(a>>11); return a;}
int main(int argc,char**argv){
  int D=argc>1?atoi(argv[1]):10;
  for(int a=0;a<1024;a++)for(int b=0;b<1024;b++)mulT[a][b]=pmul(a,b);
  // conj: t(x) -> t(x^{-1}) = t(x^10) mod x^11-1 then reduce mod Phi
  for(int t=0;t<1024;t++){int r=0;for(int i=0;i<10;i++) if(t>>i&1) r^=1<<((11-i)%11); r=cyc11(r);
    // reduce 11-bit poly mod Phi: x^10 = 1+x+..+x^9
    if(r>>10&1) r^=0x7FF; conjT[t]=r&0x3FF;}
  // lift: t*e mod x^11-1, e = x+..+x^10
  for(int t=0;t<1024;t++){int r=0;for(int i=0;i<10;i++) if(t>>i&1){ int e=0x7FE; r^=cyc11(e<<i);} liftT[t]=cyc11(r);}
  // subfield F32: conj(t)==t
  int sub[64],ns=0; for(int t=0;t<1024;t++) if(conjT[t]==t) sub[ns++]=t;
  fprintf(stderr,"subfield size %d\n",ns);
  // charts: per cycle a map T in SL2(F2) applied to (x,z): T0=id,T1=(x,z)->(z,x),T2=(x,z)->(x+z? ...)
  // We represent T as acting on binary (x,z) masks: newx = Txx*x ^ Txz*z, newz = Tzx*x ^ Tzz*z
  int TT[3][4]={{1,0,0,1},{0,1,1,0},{1,1,1,0}}; // id, swap, (x,z)->(x^z, x)
  long surv=0, tested=0;
  for(int c1=0;c1<3;c1++)for(int c2=0;c2<3;c2++){
   for(int ia=0;ia<ns;ia++)for(int ig=0;ig<ns;ig++)for(int be=0;be<1024;be++){
    int al=sub[ia],ga=sub[ig],bb=conjT[be];
    tested++;
    int ok=1;
    // enumerate a=(a1,a2) nonzero
    for(int a1=0;a1<1024&&ok;a1++)for(int a2=(a1==0);a2<1024;a2++){
      int z1=mulT[a1][al]^mulT[a2][bb], z2=mulT[a1][be]^mulT[a2][ga];
      int x1=liftT[a1],x2=liftT[a2],zz1=liftT[z1],zz2=liftT[z2];
      int *T=TT[c1]; int X1=(T[0]?x1:0)^(T[1]?zz1:0), Z1=(T[2]?x1:0)^(T[3]?zz1:0);
      T=TT[c2]; int X2=(T[0]?x2:0)^(T[1]?zz2:0), Z2=(T[2]?x2:0)^(T[3]?zz2:0);
      int w=__builtin_popcount(X1|Z1)+__builtin_popcount(X2|Z2);
      if(w<D){ok=0;break;}
    }
    if(ok){surv++; printf("%d %d %d %d %d\n",c1,c2,al,be,ga); fflush(stdout);}
   }
   fprintf(stderr,"chart %d %d done, tested %ld surv %ld\n",c1,c2,tested,surv);
  }
  return 0;}
