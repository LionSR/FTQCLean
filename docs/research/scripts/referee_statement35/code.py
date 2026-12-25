"""GF(2) structure of the code: X checks = edges, qubits = faces, Z checks = cells with zero boundary."""
from lat import build, cells

def rank_basis(vecs):
    """returns reduced basis dict pivot->vec (python int bitsets)"""
    basis = {}
    for v in vecs:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return basis

def reduce(v, basis):
    while v:
        p = v.bit_length() - 1
        if p in basis:
            v ^= basis[p]
        else:
            return v
    return 0

def bnd(lat, fset):
    s = set()
    for i in fset:
        s ^= set(lat['faces'][i]['edges'])
    return s

def analyse(L, variant):
    lat = build(L, variant)
    F = lat['faces']; nF = len(F); nE = len(lat['edges'])
    # cycles: kernel of d2. Build columns: face -> edge bitset; compute kernel dimension = nF - rank
    rows = [sum(1 << e for e in f['edges']) for f in F]
    r2 = len(rank_basis(rows))
    cl = cells(lat)
    good = [c for c in cl if not bnd(lat, c)]
    bad = [c for c in cl if bnd(lat, c)]
    cv = [sum(1 << i for i in c) for c in good]
    r3 = len(rank_basis(cv))
    k = nF - r2 - r3
    return lat, dict(L=L, variant=variant, faces=nF, edges=nE, rank_d2=r2, cells=len(cl),
                     bad_cells=len(bad), rank_d3=r3, k=k)

if __name__ == '__main__':
    for L in (3, 4, 5, 6):
        for var in 'AB':
            print(analyse(L, var)[1])
