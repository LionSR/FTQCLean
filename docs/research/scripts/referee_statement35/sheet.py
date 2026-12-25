from lat import build
from sweep import Sweep
from code import rank_basis, reduce, cells, bnd
def sheet(lat):
    return {i for i,f in enumerate(lat['faces']) if min(v[0] for v in f['verts'])==1}
def xlogical(lat):
    """X logical: face set orthogonal to all Z-stabilisers (good cells), not in span of edge rows."""
    F=lat['faces']; nF=len(F)
    cl=[c for c in cells(lat) if not bnd(lat,c)]
    # solve: find vector x in GF(2)^nF with <x,cell>=0 all cells, x not in rowspace of d2^T
    # nullspace of cell matrix
    rows=[sum(1<<i for i in c) for c in cl]
    # gaussian elimination to get nullspace
    piv={}; R=[]
    for r in rows:
        for p,(rr) in piv.items():
            if r>>p&1: r^=rr
        if r:
            p=r.bit_length()-1
            for q in list(piv):
                if piv[q]>>p&1: piv[q]^=r
            piv[p]=r
    free=[i for i in range(nF) if i not in piv]
    edgerows=rank_basis([sum(1<<fi for fi,f in enumerate(F) if e in f['edges']) for e in lat['edges'].values()])
    for fr in free:
        x=1<<fr
        for p,r in piv.items():
            if r>>fr&1: x|=1<<p
        if reduce(x,edgerows):
            return x
def logical(lat, err, xl):
    return bin(sum(1<<i for i in err)&xl).count('1')%2
if __name__=='__main__':
    import itertools
    for L in (9,10):
        lat=build(L,'A'); S=sheet(lat); xl=xlogical(lat)
        sw=Sweep(lat,(1,1,1))
        print(L,len(S),'synd',len(sw.syndrome(S)),'logical',logical(lat,S,xl))
        for w in itertools.product((-1,1),repeat=3):
            sw=Sweep(lat,w); print(w,'active on S:',len(sw.active(sw.syndrome(S))), 'S fixed', sw.step(S)==S)
