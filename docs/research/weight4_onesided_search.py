import random, itertools, sys, time
src=open(__import__('os').path.join(__import__('os').path.dirname(__file__),'weight4_graph_search.py')).read().split("best=[];")[0].replace("seed=int(sys.argv[1]); TL=float(sys.argv[2]); rnd=random.Random(seed)","")
exec(src)
seed=int(sys.argv[1]); TL=float(sys.argv[2]); rnd=random.Random(seed)
def simple_cycles(V,E):
    # cycles of length 2..4 passing each vertex once
    out=set(); n=len(E)
    adj={v:[] for v in range(V)}
    for i,(a,b) in enumerate(E): adj[a].append((b,i)); adj[b].append((a,i))
    def dfs(start,v,vis,mask,depth):
        for (w,i) in adj[v]:
            if mask>>i&1: continue
            if w==start and depth>=1: out.add(mask|1<<i); continue
            if w in vis or depth>=3: continue
            dfs(start,w,vis|{w},mask|1<<i,depth+1)
    for s0 in range(V): dfs(s0,s0,{s0},0,0)
    return list(out)
found=0; tried=0; onesided=0; t0=time.time(); ex=[]
while time.time()-t0<TL:
    V=rnd.randint(4,10); E=[]; deg=[0]*V
    for _ in range(rnd.randint(V,2*V)):
        a,b=rnd.sample(range(V),2)
        if deg[a]<4 and deg[b]<4: E.append((a,b)); deg[a]+=1; deg[b]+=1
    n=len(E)
    if n<5 or n>20: continue
    cyc=simple_cycles(V,E)
    if not cyc: continue
    p=rnd.choice([1.0,0.8,0.6])
    Z=[c for c in cyc if rnd.random()<p]
    tried+=1
    zmem=[frozenset(j for j,z in enumerate(Z) if z>>i&1) for i in range(n)]
    # one-sided edge at a degree>=3 vertex
    os=False
    for v in range(V):
        st=[i for i,(a,b) in enumerate(E) if v in (a,b)]
        if len(st)<3: continue
        for e in st:
            P=set()
            for z in Z:
                if z>>e&1:
                    P|={f for f in st if f!=e and z>>f&1}
            if len(P)==1: os=True
    if not os: continue
    onesided+=1
    small = any(len(m)==0 for m in zmem) or any(zmem[a]==zmem[b] for a in range(n) for b in range(a+1,n))
    if not small:
        found+=1
        stars=[sum(1<<i for i,(a,b) in enumerate(E) if v in (a,b)) for v in range(V)]
        bX=rank_basis(stars); bZ=rank_basis(Z); k=n-len(bX)-len(bZ)
        if k>0:
            dX=mindist(n,Z,bX,6); dZ=mindist(n,stars,bZ,6)
            ex.append((min(dX or 99,dZ or 99),dX,dZ,n,k,V))
ex.sort(reverse=True)
print(seed,"tried",tried,"onesided",onesided,"no weight<=2 commuting X op:",found,"best (d,dX,dZ,n,k,V):",ex[:4])
