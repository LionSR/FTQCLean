from collections import Counter
from fam import pattern
def run(pat):
    E=set(i for i,b in enumerate(pat) if b); C=Counter()
    while True:
        A=sorted(e for e in E|{x+1 for x in E} if (e in E)!=((e-1) in E))
        if not A: return C
        fl=set();mv={}
        for i,x in enumerate(A):
            dl=x-A[i-1] if i>0 else None; dr=A[i+1]-x if i+1<len(A) else None
            if dr is not None and (dl is None or dr<dl): fl.add(x);mv[x]=1
            elif dl is not None and (dr is None or dl<dr): fl.add(x-1);mv[x]=-1
        for i,x in enumerate(A):
            m=mv.get(x,0)
            if i+1<len(A) and m==-1 and not any(e in E for e in range(x,A[i+1])): C[A[i+1]-x]+=1
            if i>0 and m==1 and not any(e in E for e in range(A[i-1],x)): C[x-A[i-1]]+=1
        E^=fl
for l in [3,4,5]:
    C=run(pattern(6,l,1.0)); print(l,sorted(C.items()))
