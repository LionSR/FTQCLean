# Exhaustive: data graph up to isomorphism (atlas) x neighbours of the reference x H pattern.
import sys, math, itertools
from networkx.generators.atlas import graph_atlas_g
from gcode import graph_code2
n=int(sys.argv[1]); r0=float(sys.argv[2])
graphs=[g for g in graph_atlas_g() if g.number_of_nodes()==n]
lo,hi=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>4 else (0,len(graphs))
bestT=(-9,None); bestH=(-9,None); cand=[]; cnt=0
for gi,g in enumerate(graphs):
    if not lo<=gi<hi: continue
    E=list(g.edges())
    for nbmask in range(1,1<<n):
        adj=[[] for _ in range(n+1)]
        for u,v in E: adj[u+1].append(v+1); adj[v+1].append(u+1)
        for i in range(n):
            if nbmask>>i&1: adj[0].append(i+1); adj[i+1].append(0)
        for hp in range(1<<n):
            C=graph_code2(n,adj,hp); cnt+=1
            a,b=C.best(r0)
            if a-r0>bestT[0]: bestT=(a-r0,(gi,nbmask,hp))
            if b-1>bestH[0]: bestH=(b-1,(gi,nbmask,hp))
            if a>r0+1e-9 or b>1+1e-9: cand.append((gi,nbmask,hp,a,b))
print("n",n,"r0",r0,"codes",cnt,"best rT-r0",bestT,"best rH-1",bestH,"candidates",len(cand),cand[:5],flush=True)
