from full import *
import time
def setup(L):
    C=rdfull(L,True)
    mn=np.array([min(v[0] for v in I) for I in C.info]); low=mn==1
    ce=np.array([np.mean(I,0)[1:] for I in C.info]); return C,low,ce
def codes(C,E): return (C.syn(E)[C.ve]*(1<<np.arange(8))).sum(1)
def allfrozen(C,base,tiles,w):
    T=C.table(w)[:,:,0]<C.nf; b=codes(C,base); by={}
    for x in tiles:
        c=codes(C,x)
        for v in np.nonzero(c)[0]: by.setdefault(v,[]).append(int(c[v]))
    for v in range(C.nv):
        l=by.get(v,[]); S={int(b[v])}
        for c in l: S|={s^c for s in S}
        if any(T[v,s] for s in S): return False
    return True
def attempt(C,low,ce,w,K,g,oy,oz,order,verbose=False):
    r=lambda y0,z0,a,b: low&(ce[:,0]>=y0)&(ce[:,0]<y0+a)&(ce[:,1]>=z0)&(ce[:,1]<z0+b)
    ym,zm=ce[low].max(0); cells=[(oy+i*K,oz+j*K) for i in range(-1,int(ym/K)+2) for j in range(-1,int(zm/K)+2)]
    base=np.zeros(C.nf,bool); sizes=[]
    regs=[lambda y,z:r(y,z,K-g,K-g),(lambda y,z:r(y+K-g,z,g,K-g)) if order==0 else (lambda y,z:r(y,z+K-g,K-g,g)),lambda y,z:r(y,z,K,K)]
    for n,R in enumerate(regs):
        t=[]
        for y,z in cells:
            a=R(y,z)
            if n: a=a&(low^base)
            if not a.any(): continue
            E,k=relax(C,base^a,w)
            if k is None: return None
            if (E^base).any(): t.append(E^base)
        if not allfrozen(C,base,t,w): return None
        sizes.append(max([int(x.sum()) for x in t],default=0))
        for x in t: base=base^x
    return base,sizes
if __name__=="__main__":
    t0=time.time(); C,low,ce=setup(11)
    print("faces",C.nf,"low",low.sum(),"syndrome of the sheet",C.syn(low).sum())
    for w in itertools.product((-1,),(1,-1),(1,-1)):
        n=0
        for K in (8,12):
            for g in (3,4,5,6):
                for oy in np.arange(0.25,K,1):
                    for oz in np.arange(.25,K,1):
                        if time.time()-t0>540 or n>=2: break
                        for o in (0,1):
                            x=attempt(C,low,ce,w,K,g,oy,oz,o)
                            if x and C.syn(x[0]).sum()==0 and x[0].any():
                                print("w",w,"K",K,"g",g,"offset",oy,oz,"order",o,"sizes",x[1],"equals the sheet",bool((x[0]==low).all()),"x-layer 1 parity ok","%.0fs"%(time.time()-t0),flush=True); n+=1
        print("w",w,"found",n,flush=True)
