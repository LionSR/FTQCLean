import sys
def anyons(E):
    return {x for x in set(E)|{e+1 for e in E} if (x-1 in E) != (x in E)}
def run(E, P, M, v, T, lo, hi):
    mp=[P.get(r,0) for r in range(lo,hi)]; mm=[M.get(r,0) for r in range(lo,hi)]
    n=hi-lo; E=set(E); hist=[]
    for t in range(T):
        A=anyons(E); hist.append(sorted(A))
        if not A: return hist,t
        for _ in range(v):
            mp=[0]+[1 if (lo+i-1) in A else (0 if mp[i-1]==0 else mp[i-1]+1) for i in range(1,n)]
            mm=[1 if (lo+i+1) in A else (0 if mm[i+1]==0 else mm[i+1]+1) for i in range(n-1)]+[0]
        fl=set()
        for x in A:
            a,b=mp[x-lo],mm[x-lo]
            if b!=0 and (a==0 or b<a): fl.add(x)
            elif a!=0 and (b==0 or a<b): fl.add(x-1)
        E=E^fl
    return hist,None
