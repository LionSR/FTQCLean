import networkx as nx
from networkx.generators.atlas import graph_atlas_g
G7=[g for g in graph_atlas_g() if g.number_of_nodes()==7]
buckets={}; out=[]
for g in G7:
    for mask in range(128):
        h=g.copy(); h.add_node(7)
        for i in range(7):
            if mask>>i&1: h.add_edge(i,7)
        key=(h.number_of_edges(), tuple(sorted(d for _,d in h.degree())), nx.weisfeiler_lehman_graph_hash(h,iterations=3))
        lst=buckets.setdefault(key,[])
        if any(nx.is_isomorphic(h,x) for x in lst): continue
        lst.append(h); out.append(h)
print(len(out))
with open('graphs8.txt','w') as f:
    for h in out:
        E=list(h.edges()); f.write(str(len(E))+' '+' '.join('%d %d'%e for e in E)+'\n')
