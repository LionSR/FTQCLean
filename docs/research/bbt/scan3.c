#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __uint128_t u128;
static int n,n2,l,m;
static int hb(u128 v){ unsigned long long hi=(unsigned long long)(v>>64), lo=(unsigned long long)v; return hi?127-__builtin_clzll(hi):63-__builtin_clzll(lo);}
typedef struct {u128 v[130]; int piv[130]; int r;} Basis; // piv-indexed
static int insert(Basis*B,u128 x){ for(int i=0;i<B->r;i++){ if((x>>B->piv[i])&1) x^=B->v[i]; } if(!x) return 0; int p=hb(x);
  for(int i=0;i<B->r;i++) if((B->v[i]>>p)&1) B->v[i]^=x; B->v[B->r]=x; B->piv[B->r]=p; B->r++; return 1;}
static int inspan(Basis*B,u128 x){ for(int i=0;i<B->r;i++) if((x>>B->piv[i])&1) x^=B->v[i]; return x==0;}
static int idx(int i,int j){return ((i%l+l)%l)*m+((j%m+m)%m);}
int main(int argc,char**argv){ l=atoi(argv[1]); m=atoi(argv[2]); n2=l*m; n=2*n2; if(n>128){fprintf(stderr,"too big\n");return 1;}
  long tot=0,kpos=0,pass=0,full=0,notfull=0;
  for(int a1=1;a1<n2;a1++)for(int a2=a1+1;a2<n2;a2++)for(int b1=1;b1<n2;b1++)for(int b2=b1+1;b2<n2;b2++){
    int A[3][2]={{0,0},{a1/m,a1%m},{a2/m,a2%m}}, Bm[3][2]={{0,0},{b1/m,b1%m},{b2/m,b2%m}};
    tot++;
    // HX row (i,j): A-part bits idx(i+a), B-part bits n2+idx(i+b)
    static Basis X,Z; X.r=0; Z.r=0;
    u128 hx[64],hz[64];
    for(int i=0;i<l;i++)for(int j=0;j<m;j++){ u128 r=0,s=0;
      for(int t=0;t<3;t++){ r|=(u128)1<<idx(i+A[t][0],j+A[t][1]); r|=(u128)1<<(n2+idx(i+Bm[t][0],j+Bm[t][1]));
        // HZ = [B^T | A^T]: row (i,j) has B^T part bits idx(i-b), A^T part n2+idx(i-a)
        s|=(u128)1<<idx(i-Bm[t][0],j-Bm[t][1]); s|=(u128)1<<(n2+idx(i-A[t][0],j-A[t][1])); }
      hx[i*m+j]=r; hz[i*m+j]=s; insert(&X,r); insert(&Z,s);}
    int k=n-X.r-Z.r; if(k<=0) continue; kpos++;
    // kernel of HZ: vectors v with <v, hz_row> = 0 (standard dot product) 
    // compute via RREF of Z basis: Z.v are reduced with pivots
    static u128 K[130]; int nk=0; int ispiv[128]={0}; for(int i=0;i<Z.r;i++) ispiv[Z.piv[i]]=1;
    for(int f=0;f<n;f++) if(!ispiv[f]){ u128 v=(u128)1<<f; for(int i=0;i<Z.r;i++) if((Z.v[i]>>f)&1) v|=(u128)1<<Z.piv[i]; K[nk++]=v;}
    static Basis P; P.r=0;
    for(int i=0;i<nk && P.r<n;i++) for(int i2=i;i2<nk && P.r<n;i2++){ u128 w=K[i]&K[i2]; for(int j=0;j<X.r && P.r<n;j++) insert(&P,w&X.v[j]);}
    if(P.r==n) full++; else { notfull++; if(notfull<=5) fprintf(stderr,"notfull %d %d %d %d k=%d dimR=%d\n",a1,a2,b1,b2,k,P.r);} 
    int ok=1;
    if(k>=3 && P.r<n){ for(int i=0;i<nk&&ok;i++) for(int i2=i;i2<nk&&ok;i2++) for(int i3=i2;i3<nk;i3++) if(!inspan(&P,K[i]&K[i2]&K[i3])){ok=0;break;} }
    if(!ok){pass++; printf("%d %d A %d %d B %d %d k %d\n",l,m,a1,a2,b1,b2,k);}
  }
  fprintf(stderr,"l=%d m=%d total %ld k>0 %ld passCCZ %ld Rfull %ld notfull %ld\n",l,m,tot,kpos,pass,full,notfull);
}
