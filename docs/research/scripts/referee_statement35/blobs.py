import random, sys, itertools
from lat import build
from sweep import Sweep
from sheet import sheet
L=int(sys.argv[1]); lat=build(L,'A'); S=sorted(sheet(lat)); F=lat['faces']; X,Y,Z=lat['ext']
m=int(sys.argv[2]) if len(sys.argv)>2 else 6
win=[fi for fi in S if all(m<=v[1]<=Y-m and m<=v[2]<=Z-m for v in F[fi]['cube'])]
rnd=random.Random(3)
for w in [d for d in itertools.product((-1,1),repeat=3) if d[0]==-1]:
    sw=Sweep(lat,w); nf=0
    for t in range(3000):
        k=rnd.randint(1,len(win)); U=set(rnd.sample(win,k)) if t%2 else set(win[:k])
        nf+= not sw.active(sw.syndrome(U))
    print(w,'fixed among 3000 nonempty subsets of the interior window (',len(win),'faces):',nf)
