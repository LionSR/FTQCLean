import math, numpy as np
from senum import Code, mul
from gates import H as Hg
def graph_code2(n, adj, hpat):
    N=n+1
    K=[(1<<v, sum(1<<u for u in adj[v]), 0) for v in range(N)]
    nb=adj[0]
    if not nb: return None
    vs=nb[0]
    gens=[K[v] for v in range(1,N) if v not in nb]+[mul(K[v],K[vs]) for v in nb if v!=vs]
    drop=lambda P:(P[0]>>1,P[1]>>1,P[2])
    ps=[drop(g) for g in gens]+[drop(K[0]),drop(K[vs])]
    for j in range(n):
        if hpat>>j&1: ps=[Hg(P,j) for P in ps]
    return Code(ps[:n-1],ps[n-1],ps[n],n)
def thr(C,mode,R=np.linspace(0.58,0.999,43)):
    prev=1/math.sqrt(3)
    for r in R:
        a,b=C.best(r); f=(a-r) if mode=='T' else (b-1)
        if f>1e-12:
            lo,hi=prev,r
            for _ in range(25):
                m=(lo+hi)/2; a,b=C.best(m); g=(a-m) if mode=='T' else (b-1)
                if g>1e-12: hi=m
                else: lo=m
            return hi
        prev=r
    return 1.0
