import sys, random, math, itertools, numpy as np
from senum import Code, mul
from gates import H as Hg
def graph_code(n, adj, hpat):
    # vertices 0 (reference) .. n ; data qubits 1..n -> bits 0..n-1
    N=n+1
    K=[]
    for v in range(N):
        x=1<<v; z=0
        for u in adj[v]: z|=1<<u
        K.append((x,z,0))
    # reduce: elements with identity on vertex 0
    # vector over F2 of generator combos; bit0 of x,z
    def comb(a):
        g=(0,0,0)
        for i in range(N):
            if a>>i&1: g=mul(g,K[i])
        return g
    stab=[]; LX=LZ=None
    # basis of subgroup with (x0,z0)=(0,0): solve linear conditions
    rows=[]
    for i in range(N): rows.append(((K[i][0]&1),(K[i][1]&1)))
    # gaussian: find null space combos of 2 linear functionals
    basis=[]
    import itertools as it
    vecs=[]
    for a in range(1<<N):
        pass
    # small N: brute force all combos (N<=9)
    elems={}
    for a in range(1,1<<N):
        g=comb(a); key=(g[0]&1,g[1]&1)
        elems.setdefault(key,[]).append((a,g))
    # independent generators of key (0,0)
    def rank_add(B,a):
        for b in B:
            if a^b < a: a^=b
        return a
    B=[]; gens=[]
    for a,g in elems.get((0,0),[]):
        # reduce a against B (greedy xor basis)
        x=a
        for b in sorted(B,reverse=True):
            x=min(x,x^b)
        if x:
            B.append(x); gens.append(g)
        if len(gens)==n-1: break
    if len(gens)<n-1 or (1,0) not in elems or (0,1) not in elems: return None
    lx=elems[(1,0)][0][1]; lz=elems[(0,1)][0][1]
    def drop(P):  # remove vertex 0, shift
        x,z,p=P; return (x>>1, z>>1, p)
    # logical sign of Y-type at vertex0 irrelevant; drop phases from vertex 0 (X or Z there: no phase)
    gens=[drop(g) for g in gens]; lx=drop(lx); lz=drop(lz)
    ps=gens+[lx,lz]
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
if __name__=="__main__":
    n=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(int(sys.argv[3]))
    edges=[(u,v) for u in range(n+1) for v in range(u+1,n+1)]
    best={'T':(1,None),'H':(1,None)}
    for it in range(N):
        E=[e for e in edges if random.random()<0.5]
        adj=[[] for _ in range(n+1)]
        for u,v in E: adj[u].append(v); adj[v].append(u)
        hp=random.randrange(1<<n)
        C=graph_code(n,adj,hp)
        if C is None: continue
        for m in 'TH':
            t=thr(C,m)
            if t<best[m][0]: best[m]=(t,(E,hp))
    print("n",n,"samples",N,"best T",round(best['T'][0],6),best['T'][1],"best H",round(best['H'][0],6))
