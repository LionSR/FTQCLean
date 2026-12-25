import sys, itertools
from collections import Counter, defaultdict
from lat import build
from sweep import Sweep
from checks import DIRS, classify, bad_vertices
L=int(sys.argv[1]); lat=build(L,'A')
badby=defaultdict(list)
stuck=defaultdict(set)
for w in DIRS:
    sw=Sweep(lat,w)
    for v in bad_vertices(sw): badby[v].append(w)
    for fi in range(len(lat['faces'])):
        e={fi}
        for t in range(12):
            e=sw.step(e)
        if sw.syndrome(e): stuck[fi].add(w)
print('faces',len(lat['faces']),'stuck for some dir',len(stuck))
print('#dirs per bad vertex', Counter(len(x) for x in badby.values()))
print('x- bulk vertex dirs', Counter(tuple(sorted(x)) for v,x in badby.items() if classify(v,lat['ext'])=='x-'))
def where(fi):
    f=lat['faces'][fi]; return classify(min(f['verts']),lat['ext'])+'/'+classify(max(f['verts']),lat['ext'])
c=Counter()
for fi,ws in stuck.items():
    c[(tuple(sorted(set(where(fi).split('/')))), tuple(sorted(ws)))]+=1
for k,v in sorted(c.items()): print(k,v)
