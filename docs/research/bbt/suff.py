import itertools
def test(l,m,A,B):
    n2=l*m; idx=lambda g:(g[0]%l)*m+(g[1]%m)
    G=[(i,j) for i in range(l) for j in range(m)]
    def rowX(g):
        r=0
        for al in A: r|=1<<idx((g[0]-al[0],g[1]-al[1]))
        for be in B: r|=1<<(n2+idx((g[0]-be[0],g[1]-be[1])))
        return r
    def rowZ(h): # HZ = [B^T | A^T]: entry (h,q) = b(q-h) in block1, a(q-h) in block2
        r=0
        for be in B: r|=1<<idx((h[0]+be[0],h[1]+be[1]))
        for al in A: r|=1<<(n2+idx((h[0]+al[0],h[1]+al[1])))
        return r
    X=[rowX(g) for g in G]; Z=[rowZ(h) for h in G]
    def rank(vs):
        b={}
        for v in vs:
            for p in sorted(b,reverse=True):
                if v>>p&1: v^=b[p]
            if v: b[v.bit_length()-1]=v
        return len(b)
    rX,rZ=rank(X),rank(Z); k=2*n2-rX-rZ
    if k<=0: return None
    # sanity orthogonality
    assert all(bin(x&z).count('1')%2==0 for x in X[:5] for z in Z)
    S=X[0]; comp=((1<<(2*n2))-1)^S
    dimin=rZ-rank([z&comp for z in Z])
    return dimin
res={}
for l,m in [(3,3),(2,6),(3,4),(3,5),(3,6),(4,6),(3,7)]:
    n2=l*m; cnt={}
    for a1,a2 in itertools.combinations(range(1,n2),2):
        for b1,b2 in itertools.combinations(range(1,n2),2):
            A=[(0,0),(a1//m,a1%m),(a2//m,a2%m)]; B=[(0,0),(b1//m,b1%m),(b2//m,b2%m)]
            t=test(l,m,A,B)
            if t is None: continue
            cnt[t]=cnt.get(t,0)+1
    print(l,m,'dim(C_Z ∩ F2^{supp r_0}) distribution over k>0 codes:',cnt,flush=True)
