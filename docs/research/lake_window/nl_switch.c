/* Exhaustive search for double leaks in Lake's finite-speed decoder (LakeFin.stepF),
   from trivial messages. Messages carry the world-line id of the anyon they hit.
   Usage: nl v N [tmax]  -- all error sets on edges [0,N) (edge r = <r,r+1>).
   Reports moves of an anyon with anyons on both sides where neither reading is "own"
   (own = nonzero and source id == id of the current nearest anyon on that side).
   Classes: LL both nonzero non-own; L0 one zero one non-own nonzero; 00 both zero. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXS 260
int v,N,S,tmax;
long cnt[3]; long single; long strictLL, oldold; long exs=-1; int exst,exsx,exsl,exsr,exsdl,exsdr; long exold=-1; int exoldt,exoldx,exoldg; int span[4096]; long ex[3][4]; long exset[3]={-1,-1,-1};
static unsigned char RS[MAXS]; static int userand=0;
long lateStrict; long L1viol2=0; long exL2=-1; int exL2t,exL2x,exL2tau; long L1viol, Xlate, Xany; double Xratio, XratioRun, L1ratio, L1ratioRun; int hcmode; long exL1=-1; int exL1t,exL1x,exL1tau; int maxStrictT=-1;
long chain3=0, chain2=0; long exc3=-1;
static int FLh[4096],FRh[4096],Xth[4096][2];
static unsigned int curset;
static int cmaxW[4096]; static int cmaxT[4096]; static int cmaxTW[4096]; static double cRun; static int cRunW;
static int maxLenRun; static unsigned __int128 Xid[4096][2]; static int dT[20000], dX[20000], nD; static int maxSw, swDeaths, swLen; static int lagDur; static int maxN;
static int partner(int u, int side){ /* Lemma R partner of an X-event of `side` at u: opposite frontier at up with distance (u-up)v */
  int F = side? FRh[u]:FLh[u];
  for(int up=u-1; up>=0; up--){ int Fp = side? FLh[up]:FRh[up]; if((side? F-Fp : Fp-F) == (u-up)*v) return up; }
  return -1; }
static void chains(int T){
  for(int u=1;u<T;u++) for(int side=0;side<2;side++){ int ts=Xth[u][side]; if(ts>u) continue;
    for(int tau=ts; tau<=u; tau++){ if((long)(u-tau)*(v-1) < span[tau]) continue;
      int len=1, cu=u, cs=side;
      while(1){ int up=partner(cu,cs); if(up<tau) break; if(Xth[up][1-cs] > tau) break; len++; if((long)(up-tau)*(v-1) < span[tau]) break; cu=up; cs=1-cs; }
      if(len>maxLenRun) maxLenRun=len; break; } }
  for(int u=1;u<T;u++) for(int side=0;side<2;side++){ int ts=Xth[u][side]; if(ts>u) continue;
      int tau=ts; while(tau<=u && (long)(u-tau)*(v-1) < span[tau]) tau++; if(tau>u) continue;
      int sw=0, len=1, cu=u, cs=side;
      while(1){ int p1=partner(cu,cs); if(p1<tau || Xth[p1][1-cs]>tau) break; len++;
        int p2=partner(p1,1-cs); if(p2<tau || Xth[p2][cs]>tau) break; len++;
        if((Xid[cu][cs] & Xid[p2][cs])==0) sw++;
        cu=p2; }
      if(sw>maxSw || (sw==maxSw && len>swLen)){ maxSw=sw; swLen=len;
        /* pre-tau deaths in the outer cones of both frontiers at tau */
        int cnt=0; for(int k=0;k<nD;k++){ if(dT[k]>=tau) continue;
          if(dX[k] > FRh[tau] && dX[k] <= FRh[tau] + (tau+1)*v) cnt++;
          if(dX[k] < FLh[tau] && dX[k] >= FLh[tau] - (tau+1)*v) cnt++; }
        swDeaths=cnt; } }
  /* lag: for late X events with late partner p1 and partner-of-partner p2 (same side), n = # same-side X events in (p2, u) */
  for(int side=0; side<2; side++){ int runStart=-1, last=-1;
    for(int u=1; u<T; u++){ int ts=Xth[u][side]; if(ts>u) continue;
      int tau=ts; while(tau<=u && (long)(u-tau)*(v-1) < span[tau]) tau++; if(tau>u) continue;
      int p1=partner(u,side); if(p1<tau || Xth[p1][1-side]>tau) continue;
      int p2=partner(p1,1-side); if(p2<tau || Xth[p2][side]>tau) continue;
      int n=0; for(int s2=p2+1; s2<u; s2++) if(Xth[s2][side]<=s2) n++;
      if(n>maxN) maxN=n;
      if(n>=1){ if(runStart<0) runStart=u; last=u; if(last-runStart>lagDur) lagDur=last-runStart; } else runStart=-1; } }
  for(int u=1;u<T;u++) for(int side=0;side<2;side++){ int ts=Xth[u][side]; if(ts>u) continue;
    for(int tau=ts; tau<=u; tau++){
      if((long)(u-tau)*(v-1) < span[tau]) continue;   /* late X wrt tau */
      chain2++;
      /* partner on other side: frontier at u' with |F(u) - F'(u')| = (u-u')v */
      int F = side? FRh[u]:FLh[u];
      for(int up=u-1; up>=tau; up--){ int Fp = side? FLh[up]:FRh[up];
        if((side? F-Fp : Fp-F) == (u-up)*v){
          if(Xth[up][1-side] <= tau && (long)(up-tau)*(v-1) >= span[tau]){ chain3++; if(exc3<0) exc3=curset; }
          break; } }
      break; }
  }
}
static int run(unsigned int set, int report){ curset=set;
  int E[MAXS]={0}, A[MAXS], mp[MAXS],mm[MAXS]; unsigned __int128 id[MAXS],mpi[MAXS],mmi[MAXS];
  int nid=0;
  for(int r=0;r<N;r++) E[r]=userand?RS[r]:((set>>r)&1);
  S=N+1; /* sites 0..N */
  for(int x=0;x<S;x++){ int a=(x<N?E[x]:0)^(x>0?E[x-1]:0); A[x]=a; id[x]=a?(((unsigned __int128)1)<<((nid++)%128)):0; mp[x]=mm[x]=0; mpi[x]=mmi[x]=0;}
  int found=0; XratioRun=0; L1ratioRun=0; cRun=0; cRunW=0; maxLenRun=0; lagDur=0; maxN=0; nD=0; maxSw=0; swDeaths=0; swLen=0;
  for(int t=0;t<tmax;t++){
    int any=0; int lo=-1,hi=-1; for(int x=0;x<S;x++) if(A[x]){any=1; if(lo<0)lo=x; hi=x;} if(!any){ chains(t); return found; }
    span[t]=hi-lo; FLh[t]=lo; FRh[t]=hi; Xth[t][0]=Xth[t][1]=1<<30;
    /* Lemma 1' test and X events, before computing moves we need messages: done after substeps below */
    unsigned __int128 alive=0; for(int x=0;x<S;x++) alive|=id[x];
    for(int k=0;k<v;k++){
      int np[MAXS],nm[MAXS]; unsigned __int128 npi[MAXS],nmi[MAXS];
      for(int r=0;r<S;r++){
        if(r>0 && A[r-1]){np[r]=1;npi[r]=id[r-1];}
        else if(r>0 && mp[r-1]){np[r]=mp[r-1]+1;npi[r]=mpi[r-1];}
        else {np[r]=0;npi[r]=0;}
        if(r<S-1 && A[r+1]){nm[r]=1;nmi[r]=id[r+1];}
        else if(r<S-1 && mm[r+1]){nm[r]=mm[r+1]+1;nmi[r]=mmi[r+1];}
        else {nm[r]=0;nmi[r]=0;}
      }
      memcpy(mp,np,sizeof np);memcpy(mpi,npi,sizeof npi);memcpy(mm,nm,sizeof nm);memcpy(mmi,nmi,sizeof nmi);
    }
    {
      int lo2=-1,hi2=-1; for(int x=0;x<S;x++) if(A[x]){ if(lo2<0)lo2=x; hi2=x; }
      for(int x=0;x<S;x++) if(A[x]){
        for(int side=0; side<2; side++){
          int has = side==0 ? (x>lo2) : (x<hi2);
          int m = side==0 ? mp[x] : mm[x];
          if(has) for(int tau=0; tau<t; tau++){
            if((long)(t-tau)*(v-1) < span[tau]) continue;
            if(m==0 || m > (t-tau+1)*v){ { double r=span[tau]>0?(double)(t-tau)*(v-1)/span[tau]:0; if(r>L1ratioRun)L1ratioRun=r; if(r>L1ratio)L1ratio=r; } L1viol++; if(exL1<0){exL1=set;exL1t=t;exL1x=x;exL1tau=tau;}
              if((long)(t-tau)*(v-2) >= span[tau]){ L1viol2++; if(exL2<0){exL2=set;exL2t=t;exL2x=x;exL2tau=tau; if(userand){fprintf(stderr,"L1(v-2) set: "); for(int r=0;r<N;r++) fputc('0'+RS[r],stderr); fprintf(stderr," t=%d x=%d tau=%d side=%d m=%d span=%d\n",t,x,tau,side,m,span[tau]);} } }
              }
          }
        }
        /* X event: extreme anyon moving outward with both readings old for some tau<=t */
        int out = 0;
        if(x==hi2 && mm[x] && (mp[x]==0 || mm[x]<mp[x])) out=1;
        if(x==lo2 && mp[x] && (mm[x]==0 || mp[x]<mm[x])) out=1;
        if(out && lo2!=hi2){ int mn = mm[x]; if(mp[x] && mp[x]<mn) mn=mp[x];
          /* both old wrt tau iff mn > (t-tau+1)v  <=> tau > t+1-mn/v ; smallest tau: */
          int tstar = t+1 - (mn-1)/v; if(tstar<0) tstar=0; Xth[t][x==hi2?1:0] = tstar; Xid[t][x==hi2?1:0] = (x==hi2)? mmi[x] : mpi[x]; }
        if(out && lo2!=hi2){
          for(int tau=0; tau<=t; tau++){
            int th=(t-tau+1)*v;
            int oldp = mp[x]==0 || mp[x]>th, oldm = mm[x]==0 || mm[x]>th;
            if(oldp&&oldm){ { int mo = (x==hi2)? mm[x] : mp[x]; int cc = mo - th; int Wt = span[tau]; if(mo && Wt>0 && Wt<4096 && cc>cmaxW[Wt]) cmaxW[Wt]=cc; if(mo && Wt>0 && cc>cmaxT[tau]){cmaxT[tau]=cc; cmaxTW[tau]=Wt;} if(mo && Wt>0 && cc>cRun){cRun=cc; cRunW=Wt;} } double r=span[tau]>0?(double)(t-tau)*(v-1)/span[tau]:0; if(r>XratioRun)XratioRun=r; if(r>Xratio)Xratio=r; Xany++; if((long)(t-tau)*(v-1) >= span[tau]){ Xlate++; if(getenv("XPRINT")) fprintf(stderr,"Xlate t=%d tau=%d W=%d excess=%.2f\n",t,tau,span[tau],(t-tau)-(double)span[tau]/(v-1)); } }
          }
        }
      }
    }
    int d[MAXS]; int flip[MAXS]={0};
    for(int x=0;x<S;x++){ d[x]=0; if(!A[x]) continue;
      if(mm[x]&&(mp[x]==0||mm[x]<mp[x])) d[x]=1; else if(mp[x]&&(mm[x]==0||mp[x]<mm[x])) d[x]=-1;
      if(d[x]){
        int L=-1,R=-1; for(int y=x-1;y>=0;y--) if(A[y]){L=y;break;} for(int y=x+1;y<S;y++) if(A[y]){R=y;break;}
        if(L>=0&&R>=0){
          int ownL = mp[x] && (mpi[x]&id[L]); int ownR = mm[x] && (mmi[x]&id[R]);
          if(ownL!=ownR && ((!ownL && mp[x]) || (!ownR && mm[x]))) single++;
          if(!ownL && !ownR){
            int aliveL = mp[x] && (mpi[x]&alive), aliveR = mm[x] && (mmi[x]&alive);
            if((mp[x]==0||aliveL) && (mm[x]==0||aliveR)){ strictLL++; if(t>maxStrictT)maxStrictT=t; if((v>2)&&(v-2)*t>=span[0]) lateStrict++; if(exs<0){exs=set;exst=t;exsx=x;exsl=mp[x];exsr=mm[x];exsdl=x-L;exsdr=R-x;} }
            int gmax=t; if(mp[x]){int g=mp[x]/v-1; if(g<gmax)gmax=g;} if(mm[x]){int g=mm[x]/v-1; if(g<gmax)gmax=g;}
            for(int g=1; g<=gmax; g++){ if((v-2)*g >= span[t-g]){ oldold++; if(exold<0){exold=set;exoldt=t;exoldx=x;exoldg=g;} break; } }
            int c = (mp[x]&&mm[x])?0:((mp[x]||mm[x])?1:2);
            cnt[c]++; found|=1<<c;
            if(exset[c]<0){exset[c]=set; ex[c][0]=t; ex[c][1]=x; ex[c][2]=mp[x]; ex[c][3]=mm[x];}
          }
        }
      }
    }
    for(int x=0;x<S;x++){ if(d[x]==1 && x<N) flip[x]=1; if(d[x]==-1 && x>0) flip[x-1]=1; }
    /* boundary: an anyon at 0 moving left or at N moving right would leave the window; confinement says it cannot */
    for(int x=0;x<S;x++){ if(A[x]&&((d[x]==-1&&x==0)||(d[x]==1&&x==N))){fprintf(stderr,"escape!\n");exit(1);} }
    for(int r=0;r<N;r++) E[r]^=flip[r];
    int nA[MAXS]; unsigned __int128 nid2[MAXS];
    for(int x=0;x<S;x++){ nA[x]=(x<N?E[x]:0)^(x>0?E[x-1]:0); nid2[x]=0; }
    /* lenient world-lines: anyons crossing the same edge annihilate; otherwise every new anyon
       inherits the union of the id-sets of all anyons whose target is its site */
    int dead[MAXS]={0};
    for(int x=0;x+1<S;x++) if(A[x]&&A[x+1]&&d[x]==1&&d[x+1]==-1){dead[x]=dead[x+1]=1;}
    for(int x=0;x<S;x++) if(A[x]&&!dead[x]){ int y=x+d[x]; if(nA[y]) nid2[y]|=id[x]; else if(nD<20000){dT[nD]=t; dX[nD]=x; nD++;} }
    for(int x=0;x<S;x++) if(A[x]&&dead[x]&&nD<20000){dT[nD]=t; dX[nD]=x; nD++;}
    for(int x=0;x<S;x++){ if(nA[x]&&!nid2[x]){fprintf(stderr,"id fail set %u t %d x %d\n",set,t,x);exit(1);} A[x]=nA[x]; id[x]=nid2[x]; }
  }
  chains(tmax); return found|8;
}
int main(int c,char**argv){
  v=atoi(argv[1]); N=atoi(argv[2]); tmax=c>3?atoi(argv[3]):4*N+40;
  if(getenv("SET")){ const char*S0=getenv("SET"); N=strlen(S0); userand=1; for(int r=0;r<N;r++) RS[r]=S0[r]=='1'; tmax=4*N+40;
    long c0=chain3,l0=chain2; run(0,0); printf("%ld %ld %.4f %d n=%d lagdur=%d switches=%d (chain events %d) pre-tau deaths in cones=%d\n", chain3-c0, chain2-l0, XratioRun, maxLenRun, maxN, lagDur, maxSw, swLen, swDeaths); return 0; }
  long noterm=0;
  if(c>9 && argv[7][0]=='r'){ userand=1; int trials=atoi(argv[4]); srand(atoi(argv[5])); double dens=atof(argv[6]);
    int W=atoi(argv[8]), D=atoi(argv[9]); double best=0;
    for(int k=0;k<trials;k++){
      for(int r=0;r<N;r++) RS[r]=0;
      for(int r=0;r<D;r++) RS[r]=(rand()/(double)RAND_MAX)<dens;
      for(int r=D+1;r<D+1+W;r++) RS[r]=1;
      for(int r=D+2+W;r<N;r++) RS[r]=(rand()/(double)RAND_MAX)<dens;
      run(k,0); if(XratioRun>best) best=XratioRun; }
    printf("runmode W=%d D=%d best Xratio=%.3f\n",W,D,best); return 0;
  }
  if(c>7){ userand=1; int iters=atoi(argv[4]); srand(atoi(argv[5])); double dens=atof(argv[6]);
    unsigned char best[MAXS]; double bs=-1;
    for(int r=0;r<N;r++) RS[r]=(rand()/(double)RAND_MAX)<dens;
    hcmode = argv[7][2]-'0'; long c0=chain3, l0=chain2; run(0,0); bs=hcmode==6?maxSw*10+swLen+XratioRun:hcmode==5?lagDur*10+maxN+XratioRun:hcmode==4?maxLenRun*10+XratioRun:hcmode==3?cRun:hcmode==2?(double)(chain3-c0)*100+(chain2-l0)+XratioRun:(hcmode?L1ratioRun:XratioRun); memcpy(best,RS,N);
    for(int it=0; it<iters; it++){
      memcpy(RS,best,N); int nf=1+rand()%3; for(int k=0;k<nf;k++){int r=rand()%N; RS[r]^=1;}
      long c1=chain3, l1=chain2; run(0,0); double sc=hcmode==6?maxSw*10+swLen+XratioRun:hcmode==5?lagDur*10+maxN+XratioRun:hcmode==4?maxLenRun*10+XratioRun:hcmode==3?cRun:hcmode==2?(double)(chain3-c1)*100+(chain2-l1)+XratioRun:(hcmode?L1ratioRun:XratioRun); if(sc>=bs){ bs=sc; memcpy(best,RS,N);} }
    memcpy(RS,best,N); run(0,0); printf("hill(mode %d): best=%.3f switches=%d len=%d deaths=%d lagdur=%d", hcmode, bs, maxSw, swLen, swDeaths, lagDur); printf(" YY(mode %d): best=%.3f lagdur=%d maxn=%d maxlen=%d", hcmode, bs, lagDur, maxN, maxLenRun); printf(" XX(mode %d): best=%.3f maxlen=%d c=%.0f W=%d set=",hcmode,bs,maxLenRun,cRun,cRunW); for(int r=0;r<N;r++) putchar('0'+best[r]); printf("\n");
  }
  else if(c>5){ userand=1; int trials=atoi(argv[4]); srand(atoi(argv[5])); double dens=c>6?atof(argv[6]):0.5;
    for(int k=0;k<trials;k++){ for(int r=0;r<N;r++) RS[r]=(rand()/(double)RAND_MAX)<dens; int f=run(k,0); if(f&8) noterm++; } }
  else for(unsigned int s=0;s<(1u<<N);s++){ int f=run(s,0); if(f&8) noterm++; }
  printf("lateX=%ld chain3=%ld ex3=%ld ",chain2,chain3,exc3); if(getenv("CTAB")){ printf("\ncmax by W:"); for(int w=1;w<4096;w++) if(cmaxW[w]>0) printf(" %d:%d",w,cmaxW[w]); printf("\ncmax by tau (c,W):"); for(int q=0;q<4096;q++) if(cmaxT[q]>0) printf(" %d:(%d,%d)",q,cmaxT[q],cmaxTW[q]); printf("\n"); } printf("maxXratio=%.3f maxL1ratio=%.3f ",Xratio,L1ratio); printf("maxStrictT=%d L1viol=%ld Xany=%ld Xlate=%ld ",maxStrictT,L1viol,Xany,Xlate); printf("L1viol(v-2)=%ld ",L1viol2); if(exL2>=0) printf("[L1(v-2) ex set=%ld t=%d x=%d tau=%d] ",exL2,exL2t,exL2x,exL2tau); if(exL1>=0) printf("[L1 ex set=%ld t=%d x=%d tau=%d] ",exL1,exL1t,exL1x,exL1tau);
  printf("single=%ld strictLL(0/alive both)=%ld oldold=%ld ",single,strictLL,oldold); if(exs>=0) printf("[strict ex set=%ld t=%d x=%d m+=%d m-=%d dL=%d dR=%d] ",exs,exst,exsx,exsl,exsr,exsdl,exsdr); if(exold>=0){printf("[oldold ex set=%ld t=%d x=%d g=%d] ",exold,exoldt,exoldx,exoldg);} printf("v=%d N=%d LL=%ld L0=%ld 00=%ld nonterminating=%ld\n",v,N,cnt[0],cnt[1],cnt[2],noterm);
  for(int k=0;k<3;k++) if(exset[k]>=0){ printf(" class %d example set=",k); for(int r=0;r<N;r++) putchar(((exset[k]>>r)&1)?'1':'0'); printf(" t=%ld x=%ld mp=%ld mm=%ld\n",ex[k][0],ex[k][1],ex[k][2],ex[k][3]); }
}
