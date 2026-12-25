from sim import *
import time
nL=len(layers('S'))
for rot in ('S','T'):
    psi0,_=code_state(rot); bad=[]
    t0=time.time()
    for k in range(-1,nL-1):
        for q in range(NQ):
            for p in 'XYZ':
                out=run(rot,[(k,q,p)],psi0)
                pa,F=accept_and_fid(rot,out,psi0,True)
                pa2,F2=accept_and_fid(rot,out,psi0,False)
                if F is not None and F<1-1e-9: bad.append(('stab',k,q,p,round(pa,4),round(F,4)))
                if F2 is not None and F2<1-1e-9 and pa2>1e-12: bad.append(('nostab',k,q,p,round(pa2,4),round(F2,4)))
    print(rot,"single faults causing accepted logical damage (with final stabilizer postselection):",[b for b in bad if b[0]=='stab'])
    print(rot,"  (check-only, no final stabilizers) count:",len([b for b in bad if b[0]=='nostab']), "time",round(time.time()-t0,1))
