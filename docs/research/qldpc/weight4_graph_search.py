import random, itertools, sys, time
seed=int(sys.argv[1]); TL=float(sys.argv[2]); rnd=random.Random(seed)
def rank_basis(rows):
    basis={}  # pivot->row
    for r in rows:
        x=r
        while x:
            p=x.bit_length()-1
            if p in basis: x^=basis[p]
            else: basis[p]=x; break
    return basis
def in_span(basis,x):
    while x:
        p=x.bit_length()-1
        if p not in basis: return False
        x^=basis[p]
    return True
def mindist(n,ker_rows,span_basis,wmax):
    for w in range(1,wmax+1):
        for c in itertools.combinations(range(n),w):
            x=0
            for i in c: x|=1<<i
            if all(bin(x&r).count('1')%2==0 for r in ker_rows) and not in_span(span_basis,x): return w
    return None
def short_cycles(V,E):
    # E list of (a,b); return bitmasks of closed walks with distinct edges length 2..4
    adj={v:[] for v in range(V)}
    for i,(a,b) in enumerate(E): adj[a].append((b,i)); adj[b].append((a,i))
    cyc=set()
    def dfs(start,v,used,mask,depth):
        for (w,i) in adj[v]:
            if mask>>i&1: continue
            m=mask|1<<i
            if w==start and depth+1>=2: cyc.add(m); continue
            if depth+1<4 and w not in used: dfs(start,w,used|{w},m,depth+1)
    for s in range(V): dfs(s,s,{s},0,0)
    return list(cyc)
best=[];t0=time.time();tried=0
while time.time()-t0<TL:
    V=rnd.randint(5,11); E=[]; deg=[0]*V
    for _ in range(rnd.randint(V,2*V)):
        a,b=rnd.sample(range(V),2)
        if deg[a]<4 and deg[b]<4: E.append((a,b)); deg[a]+=1; deg[b]+=1
    n=len(E)
    if n<6 or n>22: continue
    stars=[sum(1<<i for i,(a,b) in enumerate(E) if v in (a,b)) for v in range(V)]
    cyc=short_cycles(V,E)
    if not cyc: continue
    Z=[c for c in cyc if rnd.random()<rnd.choice([1.0,0.7,0.5])]
    if not Z: continue
    bX=rank_basis(stars); bZ=rank_basis(Z)
    k=n-len(bX)-len(bZ)
    tried+=1
    if k<1: continue
    dZ=mindist(n,stars,bZ,8); 
    if dZ is None or dZ<3: continue
    dX=mindist(n,Z,bX,8)
    if dX is None or dX<3: continue
    d=min(dX,dZ); best.append((d*d/n,d,n,k,V))
best.sort(reverse=True)
print(seed,"tried",tried,"top",best[:5])
