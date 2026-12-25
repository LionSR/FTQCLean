"""Test Lemma 1' of Statement 34 ext. (2) (RD lattice, omega=(1,1,1)) in the bulk of the referee's lattice.
Rule variants: 'min' = smallest phi (one face), 'max' = largest phi (e.g. two faces at a type II vertex)."""
import random, itertools, sys
from fractions import Fraction as Fr
from lat import build
from sweep import Sweep
L=int(sys.argv[1]); mode=sys.argv[2]; w=(1,1,1)
lat=build(L,'A'); sw=Sweep(lat,w); F=lat['faces']; X,Y,Z=lat['ext']
if mode=='max':   # rebuild table preferring largest subsets
    for v in lat['verts']:
        ff=sw.future_faces[v]; tab={}
        for r in range(len(ff),0,-1):
            for sub in itertools.combinations(ff,r):
                s=set()
                for fi in sub: s^={e for e in F[fi]['edges'] if v in sw.E[e]}
                s=frozenset(s)
                if s and s not in tab: tab[s]=sub
        sw.table[v]=tab
def typ(v):
    if v in lat['centres']: return 8
    return 1 if len(sw.pos[v])==1 else 2
O={8:Fr(0),1:Fr(1,4),2:Fr(-1,4)}; PSI={8:Fr(1,3),1:Fr(0),2:Fr(2,3)}
def ell(v):
    t=typ(v); z=[Fr(v[(i+1)%3]+v[(i+2)%3]-v[i],4) for i in range(3)]
    l=[z[i]+O[t] for i in range(3)]
    return [-(sum(l))-PSI[t]]+l
def inner(v,m): return m<=v[0]<=X-m and m<=v[1]<=Y-m and m<=v[2]<=Z-m
def svert(err):
    s=sw.syndrome(err); return {p for e in s for p in sw.E[e]}
rnd=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 0); viol=0; checked=0; ex=None
bulkF=[i for i,f in enumerate(F) if all(inner(v,6) for v in f['verts'])]
for trial in range(int(sys.argv[4]) if len(sys.argv)>4 else 150):
    err=set(rnd.sample(bulkF, rnd.randint(1,40)))
    for t in range(15):
        A0=svert(err); err=sw.step(err); A1=svert(err)
        for wv in A1:
            if not inner(wv,10): continue
            checked+=1
            lw=ell(wv)
            near=[u for u in A0 if max(abs(a-b) for a,b in zip(u,wv))<=4]
            ok=all(any(ell(u)[i]>=lw[i] for u in near) for i in (1,2,3)) and any(ell(u)[0]>=lw[0]+Fr(1,3) for u in near)
            if not ok:
                viol+=1; ex=ex or (wv,typ(wv),[ (u,typ(u)) for u in near])
print(mode,'checked',checked,'violations',viol,'example',ex)
