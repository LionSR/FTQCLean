import itertools, sys
P=23; N=24; M=(1<<P)-1
def pmul(a,b):
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
    return r
def pmod(a,m):
    dm=m.bit_length()-1
    while a.bit_length()-1>=dm:
        a^=m<<(a.bit_length()-1-dm)
    return a
def cyc(a): # reduce mod x^23-1
    while a>>P: a=(a&M)^(a>>P)
    return a
def pdivmod(a,m):
    q=0;dm=m.bit_length()-1
    while a and a.bit_length()-1>=dm:
        s=a.bit_length()-1-dm; q|=1<<s; a^=m<<s
    return q,a
def egcd(a,b):
    if b==0: return a,1,0
    q,r=pdivmod(a,b); g,x,y=egcd(b,r); return g,y,x^pmul(q,y)
X23=(1<<23)|1
# factor: find degree-11 irreducible divisors
fac=[]
for g in range(1<<11,1<<12):
    if pdivmod(X23,g)[1]==0 and g&1: fac.append(g)
g1,g2=[f for f in fac if all(pdivmod(f,h)[1] for h in range(2,1<<6) if h!=f) ][:2]
print(bin(g1),bin(g2))
def idem(g):
    other=pdivmod(X23,g)[0]
    d,u,v=egcd(other,g)   # u*other + v*g = 1
    return cyc(pmul(u,other))
e1,e2=idem(g1),idem(g2)
assert cyc(pmul(e1,e1))==e1 and cyc(pmul(e1,e2))==0
lift1=lambda a: cyc(pmul(a,e1)); lift2=lambda a: cyc(pmul(a,e2))
def symp(u,v):  # u=(x,z)
    return (bin(u[0]&v[1]).count('1')+bin(u[1]&v[0]).count('1'))&1
V2=[(lift2(1<<i),0) for i in range(11)]+[(0,lift2(1<<i)) for i in range(11)]
def perp_in(basis,cons):
    # find combinations of basis orthogonal to all cons: solve linear system
    nb=len(basis); rows=[]
    for c in cons:
        rows.append(sum(symp(b,c)<<j for j,b in enumerate(basis)))
    # kernel of matrix rows (len(cons) x nb)
    piv={};R=[]
    for r in rows:
        for p,(pr) in piv.items():
            if r>>p&1: r^=pr
        if r:
            p=r.bit_length()-1
            for q in list(piv):
                if piv[q]>>p&1: piv[q]^=r
            piv[p]=r
    free=[j for j in range(nb) if j not in piv]
    K=[]
    for f in free:
        coef=1<<f
        for p,pr in piv.items():
            if pr>>f&1: coef|=1<<p
        v=(0,0)
        for j in range(nb):
            if coef>>j&1: v=(v[0]^basis[j][0],v[1]^basis[j][1])
        K.append(v)
    return K
# F options: a,b in F2^2 (a=(ax,az)) ; vector: a on all cycle coords, b at coord 23
def Fvec(ax,az,bx,bz):
    return ((M if ax else 0)|(bx<<23),(M if az else 0)|(bz<<23))
vecs=[Fvec(*t) for t in itertools.product([0,1],repeat=4)][1:]
Flags=set()
for u,v in itertools.combinations(vecs,2):
    if symp(u,v)==0 and symp(u,u)==0:
        w=(u[0]^v[0],u[1]^v[1])
        if w!=(0,0):
            Flags.add(frozenset([u,v,w]))
Flags=[list(f)[:2] for f in Flags]
print('F options',len(Flags))
E1opts=[[]]+[[(lift1(1<<i),0),(0,lift1(1<<i))] for i in range(11)]
E1opts=[[]]
for lam in range(1<<11):
    E1opts.append([(lift1(1<<i),lift1(pmod(pmul(1<<i,lam),g1))) for i in range(11)])
E1opts.append([(0,lift1(1<<i)) for i in range(11)])
E1opts.append([(lift1(1<<i),0) for i in range(11)]+[(0,lift1(1<<i)) for i in range(11)])
out=open('p23codes.txt','w'); cnt=0
for E1 in E1opts:
    E2=perp_in(V2,E1)
    assert len(E1)+len(E2)==22
    for Fb in Flags:
        gens=Fb+E1+E2
        assert len(gens)==24
        out.write('24 '+' '.join(f'{x} {z}' for x,z in gens)+'\n'); cnt+=1
print('codes',cnt)
