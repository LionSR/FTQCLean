from sim import *
import sys, collections
rot=sys.argv[1]; nL=len(layers('S'))
psi0,_=code_state(rot)
locs=[(k,q,p) for k in range(-1,nL) for q in range(NQ) for p in 'XYZ' if not (k==nL-1 and q not in DATA)]
bad=[]
for i,a in enumerate(locs):
    for b in locs[i+1:]:
        if b[0]<a[0]: continue
        out=run(rot,[a,b],psi0); pa,F=accept_and_fid(rot,out,psi0,True)
        if F is not None and F<1-1e-9: bad.append((a,b,round(pa,4),round(F,4)))
print(rot,"locations",len(locs),"accepted logical failures from 2 faults:",len(bad))
c=collections.Counter((a[1],b[1],a[0]<=9 and b[0]>=10) for a,b,_,_ in bad)
print(" by (qubit1,qubit2,first-in-check&second-after):",sorted(c.items())[:60])
print(" distinct (pacc,F):",sorted(collections.Counter((x[2],x[3]) for x in bad).items()))
for x in bad[:25]: print(" ",x)
