import random, sys
from lat import build
from sweep import Sweep
from sheet import sheet
L=int(sys.argv[1]); w=(-1,-1,-1)
lat=build(L,'A'); S=sorted(sheet(lat)); sw=Sweep(lat,w); F=lat['faces']
X,Y,Z=lat['ext']
A={(0,0),(0,1),(1,1),(2,1),(2,2)}
edge_of={}
for fi in S:
    p,q=F[fi]['cube']; edge_of[fi]=((p[1]//2,p[2]//2),(q[1]//2,q[2]//2))  # q = p + unit
def counts(U):
    a={};b={}
    for fi in U:
        p,q=edge_of[fi]
        if (p[0]+p[1])%2==0: b[p]=b.get(p,0)+1   # up edge of even p
        else: a[q]=a.get(q,0)+1                  # down edge of even q
    return a,b
def pred(U):
    a,b=counts(U); viol=set()
    for i in range(0,Y//2+1):
        for j in range(0,Z//2+1):
            if (i+j)%2: continue
            v=(i,j)
            if (a.get(v,0),b.get(v,0)) not in A: viol.add(('V',(2,2*i,2*j)))
            if (b.get(v,0),a.get((i+1,j+1),0)) not in A: viol.add(('C',(3,2*i+1,2*j+1)))
    return viol
def actual(U):
    return {('C' if v in lat['centres'] else 'V',v) for v in sw.active(sw.syndrome(U))}
def interior(t): v=t[1]; return 8<=v[1]<=Y-8 and 8<=v[2]<=Z-8
rnd=random.Random(2); mism=0
for trial in range(3000):
    q=rnd.random(); U={fi for fi in S if rnd.random()<q}
    P={t for t in pred(U) if interior(t)}; Q={t for t in actual(U) if interior(t)}
    if P!=Q: mism+=1
print('mismatches',mism)
# predicted frozen example: staircase suffix on one chain + empty elsewhere: exhibits boundary-touching
