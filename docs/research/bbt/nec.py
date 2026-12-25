import itertools, sys
def bb(l,m,A,B):
    n2=l*m
    idx=lambda i,j:(i%l)*m+(j%m)
    def mat(P):
        rows=[]
        for i in range(l):
            for j in range(m):
                r=0
                for (a,b) in P: r|=1<<idx(i+a,j+b)
                rows.append(r)
        return rows
    MA,MB=mat(A),mat(B)
    # HX=[A|B], HZ=[B^T|A^T]
    def T(M):
        R=[0]*n2
        for i,r in enumerate(M):
            for j in range(n2):
                if r>>j&1: R[j]|=1<<i
        return R
    HX=[MA[i]|(MB[i]<<n2) for i in range(n2)]
    HZ=[T(MB)[i]|(T(MA)[i]<<n2) for i in range(n2)]
    return HX,HZ,2*n2
def basis(vs):
    b={}
    for v in vs:
        for p in sorted(b,reverse=True):
            if v>>p&1: v^=b[p]
        if v: b[v.bit_length()-1]=v
    return list(b.values())
def inspan(v,B):
    bb_={x.bit_length()-1:x for x in B}
    for p in sorted(bb_,reverse=True):
        if v>>p&1: v^=bb_[p]
    return v==0
def kernel(rows,n):
    rows=basis(rows)
    # RREF
    rows=sorted(rows,reverse=True)
    piv={}
    for r in rows:
        for p,pr in piv.items():
            if r>>p&1: r^=pr
        if r:
            p=r.bit_length()-1
            for q in list(piv):
                if piv[q]>>p&1: piv[q]^=r
            piv[p]=r
    K=[]
    for f in range(n):
        if f in piv: continue
        v=1<<f
        for p,pr in piv.items():
            if pr>>f&1: v|=1<<p
        K.append(v)
    return K
def test(l,m,A,B):
    HX,HZ,n=bb(l,m,A,B)
    CX=basis(HX); CZperp=kernel(HZ,n)
    k=len(CZperp)-len(CX)
    if k==0: return k,None
    P=basis([u&s for u in CZperp for s in CX])
    ok=all(inspan(u,P) for u in CZperp)  # C_Z^perp ⊆ P  => no non-Clifford
    return k, (not ok)
codes={'72':(6,6,[(3,0),(0,1),(0,2)],[(0,3),(1,0),(2,0)]),
       '90':(15,3,[(9,0),(0,1),(0,2)],[(0,0),(2,0),(7,0)]),
       '108':(9,6,[(3,0),(0,1),(0,2)],[(0,3),(1,0),(2,0)]),
       '144':(12,6,[(3,0),(0,1),(0,2)],[(0,3),(1,0),(2,0)])}
for name,(l,m,A,B) in codes.items():
    print(name,test(l,m,A,B))
print('Z15 A2BGA', test(15,1,[(i,0) for i in (0,4,7,8,10,12,13,14)],[(i,0) for i in range(8)]))
