import sys
Estr,v,tq,xq,tauq=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
N=len(Estr); E=[int(c) for c in Estr]; S=N+1
anyon=lambda E: [ (E[x] if x<N else 0) ^ (E[x-1] if x>0 else 0) for x in range(S)]
A=anyon(E); mp=[0]*S; mm=[0]*S
for t in range(tq+1):
    xs=[x for x in range(S) if A[x]]
    if t==tauq: print("tau",t,"anyons",xs,"span",xs[-1]-xs[0])
    for k in range(v):
        mp=[1 if r>0 and A[r-1] else (mp[r-1]+1 if r>0 and mp[r-1] else 0) for r in range(S)]
        mm=[1 if r<S-1 and A[r+1] else (mm[r+1]+1 if r<S-1 and mm[r+1] else 0) for r in range(S)]
    if t==tq: print("t",t,"anyons",xs,"x",xq,"m+",mp[xq],"m-",mm[xq],"old threshold >",(t-tauq+1)*v); break
    d={}
    fl=set()
    for x in xs:
        if mm[x] and (mp[x]==0 or mm[x]<mp[x]): fl.add(x)
        elif mp[x] and (mm[x]==0 or mp[x]<mm[x]): fl.add(x-1)
    for r in fl: E[r]^=1
    A=anyon(E)
