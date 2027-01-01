import sys
from fam import pattern
n=int(sys.argv[1]); l=int(sys.argv[2]); c=float(sys.argv[3])
p=pattern(n,l,c); print('len',len(p))
E=set(i for i,b in enumerate(p) if b); t=0; prev=None
def runs(E):
    R=[]
    for e in sorted(E):
        if R and R[-1][1]==e: R[-1][1]=e+1
        else: R.append([e,e+1])
    return R
while E:
    A=sorted(e for e in E|{x+1 for x in E} if (e in E)!=((e-1) in E))
    R=runs(E)
    if prev is None or len(R)!=prev:
        gaps=sorted(set(R[i+1][0]-R[i][1] for i in range(len(R)-1))); spans=sorted(set(r[1]-r[0] for r in R))
        print(t, len(R), 'spans',spans[:6], spans[-2:], 'gaps',gaps[:6],gaps[-2:])
    prev=len(R)
    fl=set()
    for i,x in enumerate(A):
        dl=x-A[i-1] if i>0 else None; dr=A[i+1]-x if i+1<len(A) else None
        if dr is not None and (dl is None or dr<dl): fl.add(x)
        elif dl is not None and (dr is None or dl<dr): fl.add(x-1)
    E^=fl; t+=1
print('T',t)
