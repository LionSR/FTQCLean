"""Run the author's tile construction (stagefull.attempt logic, with their offsets search from resid.one)
and export the tiles as cubic-edge keys, for checking with the referee's own lattice and rule."""
import sys, json
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','sweep_boundaries'))
from stagefull import *
from resid import off
def attempt_tiles(C,low,ce,w,K,g,oy,oz,order):
    r=lambda y0,z0,a,b: low&(ce[:,0]>=y0)&(ce[:,0]<y0+a)&(ce[:,1]>=z0)&(ce[:,1]<z0+b)
    ym,zm=ce[low].max(0); cells=[(oy+i*K,oz+j*K) for i in range(-1,int(ym/K)+2) for j in range(-1,int(zm/K)+2)]
    base=np.zeros(C.nf,bool); fam=[]
    regs=[lambda y,z:r(y,z,K-g,K-g),(lambda y,z:r(y+K-g,z,g,K-g)) if order==0 else (lambda y,z:r(y,z+K-g,K-g,g)),lambda y,z:r(y,z,K,K)]
    for n,R in enumerate(regs):
        t=[]
        for y,z in cells:
            a=R(y,z)
            if n: a=a&(low^base)
            if not a.any(): continue
            E,k=relax(C,base^a,w)
            if k is None: return None
            if (E^base).any(): t.append(((y,z),E^base))
        if not allfrozen(C,base,[x for _,x in t],w): return None
        fam.append(t)
        for _,x in t: base=base^x
    return base,fam
def key(C,f):
    c,A,B,D=C.info[f]; return [list(min(A,B)),list(max(A,B))]
L=int(sys.argv[1]); C,low,ce=setup(L); out={}
for w,(oy,oz) in off.items():
    got=None
    for dy,dz in [(0,0)]+[(a,b) for a in range(0,8,2) for b in range(0,8,2)]+[(a,b) for a in range(8) for b in range(8)]:
        x=attempt_tiles(C,low,ce,w,8,3,oy+dy,oz+dz,0)
        if x and (x[0]==low).all(): got=(oy+dy,oz+dz,x[1]);break
    if got is None: out[str(w)]=None; print(L,w,'NOT FOUND',flush=True); continue
    fams=[[dict(cell=list(cell),faces=[key(C,f) for f in np.nonzero(x)[0]]) for cell,x in t] for t in got[2]]
    out[str(w)]=dict(offset=[got[0],got[1]],families=fams)
    print(L,w,'offset',got[0],got[1],'tiles',[len(t) for t in fams],'max size',max(len(x['faces']) for t in fams for x in t),flush=True)
json.dump(out,open(f'tiles_{L}.json','w'))
