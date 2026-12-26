// Two-level decodability check for fault sets of size <= 2.
// Signature of a single: rest (D4 detector bits invariant under input errors), r1 (syndrome
// coordinate, 16 bits, = syndrome of input error), (x,z) residual after the linear lift.
// Correction: h(rest) (chosen mod N: RP) + logical l(rest, r1) in N/T (CP).
// RP: for every fault-only element: wN(R + h) <= s.  CP: wT(R + h + l) <= tgtw for all elements.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
struct Red { vector<pair<int,unsigned>> rows; unsigned operator()(unsigned v) const { for (auto&r:rows) if (v>>r.first&1) v^=r.second; return v; } };
Red TX, TZ, NX, NZ;
Red readRed(){ string nm; int k; cin>>nm>>k; Red r; for(int i=0;i<k;i++){int p; unsigned row; cin>>p>>row; r.rows.push_back({p,row});} return r; }
struct D4 { u64 a[4]; bool operator==(const D4&o)const{return memcmp(a,o.a,32)==0;} };
struct H { size_t operator()(const D4&d)const{ u64 h=d.a[0]*0x9E3779B97F4A7C15ULL ^ (d.a[1]+0x1234567)*0xC2B2AE3D27D4EB4FULL ^ d.a[2]*0x165667B19E3779F9ULL ^ d.a[3]*0x27D4EB2F165667C5ULL; return h ^ (h>>29);} };
int n=17;
struct E { unsigned x,z,r1; int s; bool rp; };
int main(int argc, char**argv){
  int tgtw; cin>>tgtw;
  TX=readRed(); TZ=readRed(); NX=readRed(); NZ=readRed();
  int nl; cin>>nl; vector<pair<unsigned,unsigned>> Ls(nl); for(auto&l:Ls) cin>>l.first>>l.second;
  int m; string tag; cin>>tag>>m;
  vector<D4> d(m); vector<unsigned> kx(m), kz(m), r1(m); vector<int> kind(m);
  for(int i=0;i<m;i++){ cin>>d[i].a[0]>>d[i].a[1]>>d[i].a[2]>>d[i].a[3]>>r1[i]>>kx[i]>>kz[i]>>kind[i]; }
  unordered_map<u64,int> tT, tN; vector<pair<unsigned,unsigned>> W[3];
  auto put=[&](unordered_map<u64,int>&t,u64 k,int w){auto it=t.find(k); if(it==t.end()||it->second>w) t[k]=w;};
  vector<tuple<unsigned,unsigned,int>> P; P.push_back({0,0,0});
  for(int q=0;q<n;q++) for(int a=1;a<4;a++) P.push_back({(a&1)?1u<<q:0,(a&2)?1u<<q:0,1});
  for(int q=0;q<n;q++) for(int r=q+1;r<n;r++) for(int a=1;a<4;a++) for(int b=1;b<4;b++)
    P.push_back({((a&1)?1u<<q:0)|((b&1)?1u<<r:0),((a&2)?1u<<q:0)|((b&2)?1u<<r:0),2});
  for(auto&[x,z,w]:P){ unsigned ax=TX(x), az=TZ(z); put(tT,((u64)ax<<32)|az,w); put(tN,((u64)NX(x)<<32)|NZ(z),w);
    for(int s=w;s<=2;s++) W[s].push_back({NX(x),NZ(z)}); }
  for(int s=0;s<3;s++){ sort(W[s].begin(),W[s].end()); W[s].erase(unique(W[s].begin(),W[s].end()),W[s].end()); }
  unordered_map<D4, vector<E>, H> G; G.reserve(2*m*(size_t)m/2+10);
  auto add=[&](const D4&k, unsigned x, unsigned z, unsigned rr, int s, bool rp){ auto&g=G[k];
    for(auto&e:g) if(e.x==x&&e.z==z&&e.r1==rr){ if(rp&&!e.rp){e.rp=true; e.s=s;} else if(rp==e.rp && s<e.s) e.s=s; return; }
    g.push_back({x,z,rr,s,rp}); };
  D4 z0; memset(z0.a,0,32); add(z0,0,0,0,0,true);
  for(int i=0;i<m;i++) add(d[i],kx[i],kz[i],r1[i],1,kind[i]==1);
  for(int i=0;i<m;i++) for(int j=i;j<m;j++){
    D4 k; for(int t=0;t<4;t++) k.a[t]=d[i].a[t]^d[j].a[t];
    add(k,kx[i]^kx[j],kz[i]^kz[j],r1[i]^r1[j],2,kind[i]==1&&kind[j]==1);
  }
  long bad=0, badRP=0; int shown=0; long groups=G.size();
  for(auto&[k,g]:G){
    // candidate h from an rp element with min s (or any element if none rp)
    int best=-1; for(size_t i=0;i<g.size();i++) if(g[i].rp && (best<0||g[i].s<g[best].s)) best=i;
    vector<pair<unsigned,unsigned>> cands;
    if(best>=0){ auto&e0=g[best]; for(auto&[gx,gz]:W[e0.s]) cands.push_back({NX(e0.x)^gx,NZ(e0.z)^gz}); }
    else { auto&e0=g[0]; for(auto&[gx,gz]:W[2]) cands.push_back({NX(e0.x)^gx,NZ(e0.z)^gz}); }
    bool ok=false, rpok=false;
    // subgroups by r1
    map<unsigned, vector<int>> sub; for(size_t i=0;i<g.size();i++) sub[g[i].r1].push_back(i);
    for(auto&[cx,cz]:cands){
      bool good=true;
      for(auto&e:g) if(e.rp){ auto jt=tN.find(((u64)NX(e.x^cx)<<32)|NZ(e.z^cz)); if(jt==tN.end()||jt->second>e.s){good=false;break;} }
      if(!good) continue;
      rpok=true;
      for(auto&[rr,idx]:sub){
        bool any=false;
        for(auto&l:Ls){ bool gl=true;
          for(int i:idx){ auto&e=g[i]; auto it=tT.find(((u64)TX(e.x^cx^l.first)<<32)|TZ(e.z^cz^l.second)); if(it==tT.end()||it->second>tgtw){gl=false;break;} }
          if(gl){any=true;break;} }
        if(!any){good=false;break;}
      }
      if(good){ok=true;break;}
    }
    if(!ok){ bad++; if(!rpok) badRP++; if(shown<12){ shown++; printf("bad group %llx %llx %llx %llx %s:",k.a[0],k.a[1],k.a[2],k.a[3], rpok?"CP":"RP"); for(auto&e:g) printf(" (%x,%x,r%x,s%d,%s)",e.x,e.z,e.r1,e.s,e.rp?"rp":"cp"); printf("\n"); } }
  }
  printf("singles %d groups %ld bad %ld badRP %ld\n", m, groups, bad, badRP);
}
