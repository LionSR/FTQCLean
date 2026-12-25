import itertools, sys
from collections import Counter
from lat import build
from sweep import Sweep
from sheet import sheet
L=int(sys.argv[1]); w=tuple(int(c) for c in sys.argv[2].split(','))
lat=build(L,'A'); S=sheet(lat); sw=Sweep(lat,w); E=sw.E; F=lat['faces']
X,Y,Z=lat['ext']
def interior(v): return 6<=v[1]<=Y-6 and 6<=v[2]<=Z-6
pat=Counter()
for v in lat['verts']:
    if not interior(v): continue
    fs=[fi for fi in sw.vfaces[v] if fi in S]
    if not fs: continue
    bad=[]
    for r in range(1,len(fs)+1):
        for sub in itertools.combinations(fs,r):
            s=set()
            for fi in sub: s^={e for e in F[fi]['edges'] if v in E[e]}
            s=frozenset(s)
            if s and s<=sw.pos[v] and s in sw.table[v]:
                rel=tuple(sorted(tuple(tuple(c-d for c,d in zip(p,v)) for p in F[fi]['cube']) for fi in sub))
                bad.append(rel)
    typ=('C' if v in lat['centres'] else 'V')+str(v[0])+'/'+str((v[1]+v[2])%4)
    pat[(typ,len(fs),tuple(sorted(bad)))]+=1
for k,c in pat.items(): print(c,k[0],'nfaces',k[1],'active subsets:',k[2])
