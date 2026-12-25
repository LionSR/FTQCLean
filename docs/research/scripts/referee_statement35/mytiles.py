"""Referee's own construction of tiles with the recipe of the author (cells of side K=8 doubled,
gap g=3; family 1: [y0,y0+K-g)x[z0,z0+K-g); family 2: [y0+K-g,y0+K)x[z0,z0+K-g); family 3: whole cell;
each tile = relaxation under the rule of (base + region) minus base), built with lat.py/sweep.py."""
import sys, json
from lat import build
from sweep import Sweep
from sheet import sheet
def gen(L, w, oy, oz, K=8, g=3):
    lat=build(L,'A'); S=sheet(lat); sw=Sweep(lat,w); F=lat['faces']
    def ce(fi):
        f=F[fi]; pts=list(f['centres'])+list(f['cube'])
        return (sum(p[1] for p in pts)/4, sum(p[2] for p in pts)/4)
    C={fi:ce(fi) for fi in S}
    ym=max(c[0] for c in C.values()); zm=max(c[1] for c in C.values())
    cells=[(oy+i*K,oz+j*K) for i in range(-1,int(ym/K)+2) for j in range(-1,int(zm/K)+2)]
    def reg(y0,z0,a,b): return {fi for fi,c in C.items() if y0<=c[0]<y0+a and z0<=c[1]<z0+b}
    regs=[lambda y,z:reg(y,z,K-g,K-g), lambda y,z:reg(y+K-g,z,g,K-g), lambda y,z:reg(y,z,K,K)]
    base=set(); fams=[]
    for n,R in enumerate(regs):
        t=[]
        for y,z in cells:
            a=R(y,z)
            if n: a=a&(S^base)
            if not a: continue
            E=base^a
            for k in range(400):
                E2=sw.step(E)
                if E2==E: break
                E=E2
            else:
                return None
            if E^base: t.append(((y,z),E^base))
        fams.append(t)
        for _,x in t: base^=x
    key=lambda fi: [list(p) for p in sorted(F[fi]['cube'])]
    return dict(offset=[oy,oz], families=[[dict(cell=list(c),faces=[key(fi) for fi in x]) for c,x in fam] for fam in fams]), base==S
if __name__=='__main__':
    L=int(sys.argv[1])
    off={(-1,1,1):(0.25,1.25),(-1,1,-1):(0.25,0.25),(-1,-1,1):(0.25,0.25),(-1,-1,-1):(0.25,0.25)}
    out={}
    for w,(oy,oz) in off.items():
        d,eq=gen(L,w,oy,oz); out[str(w)]=d; print(L,w,'xor equals sheet',eq,flush=True)
    json.dump(out,open(f'mytiles_{L}.json','w'))
