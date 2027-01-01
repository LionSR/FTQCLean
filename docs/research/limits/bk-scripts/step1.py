# All outputs (abs-sorted Bloch vectors) of one round of every graph code n<=N1 at radius r0, every syndrome.
import sys, math, numpy as np
from networkx.generators.atlas import graph_atlas_g
from gcode import graph_code2
r0=float(sys.argv[1]); N1=int(sys.argv[2]); out=set()
for n in range(2,N1+1):
    for g in [g for g in graph_atlas_g() if g.number_of_nodes()==n]:
        E=list(g.edges())
        for nb in range(1,1<<n):
            adj=[[] for _ in range(n+1)]
            for u,v in E: adj[u+1].append(v+1); adj[v+1].append(u+1)
            for i in range(n):
                if nb>>i&1: adj[0].append(i+1); adj[i+1].append(0)
            for hp in range(1<<n):
                v,_=graph_code2(n,adj,hp).outputs(r0)
                for s in range(v.shape[1]):
                    w=tuple(sorted(np.round(np.abs(v[:,s]),9)))
                    out.add(w)
out=sorted(out)
print(len(out),file=sys.stderr)
for w in out: print(*w)
