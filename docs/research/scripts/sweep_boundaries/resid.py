from stagefull import *
from multiprocessing import Pool
off={(-1,1,1):(0.25,1.25),(-1,1,-1):(0.25,0.25),(-1,-1,1):(0.25,0.25),(-1,-1,-1):(0.25,0.25)}
def one(L):
    C,low,ce=setup(L); out=[]
    for w,(oy,oz) in off.items():
        got=None
        for dy,dz in [(0,0)]+[(a,b) for a in range(0,8,2) for b in range(0,8,2)]+[(a,b) for a in range(8) for b in range(8)]:
            x=attempt(C,low,ce,w,8,3,oy+dy,oz+dz,0)
            if x and (x[0]==low).all(): got=(oy+dy,oz+dz,x[1]);break
        out.append((w,got))
    # is the sheet a logical operator? rank test over GF(2) with the cells whose 12 faces are all present is replaced by a crossing count
    return L,C.nf,out
def endtoend(a):
    L,q,seed=a   # every missing tile = hole with probability q; then Algorithm 1 of the paper without noise
    C,low,ce=setup(L); rng=np.random.default_rng(seed); w=(-1,-1,-1)
    # keep tiles independently with prob 1-q in every stage, later stages only where the earlier neighbours are complete
    cy=np.floor((ce-0.25)/8).astype(int); E=np.zeros(C.nf,bool); bad=set()
    for y in range(-1,L):
        for z in range(-1,L):
            if rng.random()<q: bad.add((y,z))
    E=low&np.array([tuple(c) not in bad for c in cy]); E,_=relax(C,E,w)
    for w2 in itertools.product((1,-1),repeat=3):
        for _ in range(3*L): E=C.step(E,w2,0,0,rng)
    ok=not C.syn(E).any()
    # crossing parity with a line in x direction through the middle
    y0,z0=L+1.37,L+.21; par=0
    for f in np.nonzero(E)[0]:
        c,A,B,D=C.info[f]; M=np.array([[A[1]-c[1],B[1]-c[1]],[A[2]-c[2],B[2]-c[2]]],float)
        if abs(np.linalg.det(M))>1e-9:
            u=np.linalg.solve(M,[y0-c[1],z0-c[2]]); par^=int((0<u).all() and (u<1).all())
    return ok,par,len(bad)
if __name__=="__main__":
    with Pool(4) as P:  # sizes 9 to 16, then the final decoder
        for r in P.imap(one,[9,10,11,12,13,14,15,16]): print(r[0],r[1],[(w,g is not None, g and g[2]) for w,g in r[2]],flush=True)
        for L,q in ((16,.0),(16,.1),(16,.3)):
            r=P.map(endtoend,[(L,q,s) for s in range(8)]); print("end to end L",L,"hole rate",q,"(syndrome cleared, logical class):",[x[:2] for x in r],flush=True)
