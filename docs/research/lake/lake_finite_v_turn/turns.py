# v=inf: for every anyon that recedes across an error-free gap and later turns to approach,
# record D (facing gap at the turn), F1 (far-neighbour distance during the recession, max),
# F2 (far-neighbour distance at the turn). Criterion margin: F2 - F1 - D.
import sys
from fam import pattern
def run(p):
    E=set(i for i,b in enumerate(p) if b); A=sorted(e for e in E|{x+1 for x in E} if (e in E)!=((e-1) in E))
    ids={x:k for k,x in enumerate(A)}; nid=len(A); state={}; out=[]; t=0
    while A:
        fl=set();mv={}
        for i,x in enumerate(A):
            dl=x-A[i-1] if i>0 else None; dr=A[i+1]-x if i+1<len(A) else None
            if dr is not None and (dl is None or dr<dl): fl.add(x);mv[x]=1
            elif dl is not None and (dr is None or dl<dr): fl.add(x-1);mv[x]=-1
            else: mv[x]=0
        for i,x in enumerate(A):
            k=ids[x]
            for side in (1,-1):
                j=i+side
                if not (0<=j<len(A)): continue
                y=A[j]; lo,hi=min(x,y),max(x,y)
                if any(e in E for e in range(lo,hi)): continue
                D=hi-lo; far=i-side
                F=abs(x-A[far]) if 0<=far<len(A) else None
                st=state.get((k,side))
                if mv[x]==-side:
                    if st is None: state[(k,side)]=[t,D,F or 0]
                    else: st[2]=max(st[2],F or 0)
                elif mv[x]==side and st is not None:
                    out.append((t,st[0],D,st[2],F)); del state[(k,side)]
        E^=fl; B=sorted(e for e in E|{x+1 for x in E} if (e in E)!=((e-1) in E)); Bs=set(B)
        new={}
        for x in A:
            m=mv[x]
            if x+m in Bs and x+m not in new: new[x+m]=ids[x]
        for y in B:
            if y not in new: new[y]=nid; nid+=1
        ids=new; A=B; t+=1
    return out
n=6; l=int(sys.argv[1]); c=float(sys.argv[2])
p=pattern(n,l,c); out=run(p)
from collections import Counter
C=Counter((D,F1,F2,t-t0) for t,t0,D,F1,F2 in out)
for (D,F1,F2,dur),m in sorted(C.items()): print(f'D={D} F1={F1} F2={F2} recession {dur} steps  x{m}  margin F2-F1-D={None if F2 is None else F2-F1-D}')
