# mirrors the Lean definitions exactly
P=23; M=(1<<P)-1; TOP=1<<23
def rotN(j,x):
    y=x&M; return (((y>>j)|(y<<(P-j)))&M)|(x&TOP)
def cmulN(p,x):
    r=0
    for j in range(P):
        if p>>j&1: r^=rotN(j,x)
    return r
def revN(a):
    r=0
    for k in range(P):
        if a>>k&1: r|=1<<((P-k)%P)
    return r
def pm(a,b): return cmulN(revN(a),b)
def powN(a,n):
    r=None; b=a
    while n:
        if n&1: r=b if r is None else pm(r,b)
        b=pm(b,b); n>>=1
    return r
e1N=0x7acca1; e2N=revN(e1N); assert e2N==0x5335f
B=[cmulN(e1N,1<<i) for i in range(11)]
def combN(c):
    r=0
    for i in range(11):
        if c>>i&1: r^=B[i]
    return r
I=[combN(c) for c in range(2048)]; assert len(set(I))==2048
Iset={v:c for c,v in enumerate(I)}
T=[Iset[cmulN(e1N,1<<k)] for k in range(24)]
print("T",T)
u=e2N; assert u in Iset
for a in I: assert pm(a,u)==a if False else cmulN(revN(a),u)==a
def inv(a): return revN(powN(a,2046))
for a in I[1:]: assert cmulN(inv(a),a)==u
pc=lambda v: bin(v&((1<<24)-1)).count('1')
def dot(a,b): return pc(a&b)&1
def form(v,w): return (dot(v[1],w[0])+dot(v[0],w[1]))&1
# E2 image check, polyAct e2 idempotent on its image
# witnesses: for lam=combN(c), E = {(cmulN p u, cmulN p lam)} + {v: cmulN e2N v = v, v ⊥ rot^j (u,lam)}
import itertools
e2img=[cmulN(e2N,1<<i) for i in range(11)]
def span(vs):
    out=[(0,0)]
    for v in vs: out+= [(a^v[0],b^v[1]) for a,b in out]
    return out
rows=[]
for c in range(2048):
    lam=combN(c); g=(u,lam)
    G=[(cmulN(1<<j,u),cmulN(1<<j,lam)) for j in range(11)]  # graph part basis? use p=2^j
    # annihilator in e2V
    e2V=[(b,0) for b in e2img]+[(0,b) for b in e2img]
    rot=[(rotN(j,u),rotN(j,lam)) for j in range(P)]
    A=[]
    # brute: kernel via linear algebra
    rws=[sum(form(b,r)<<k for k,b in enumerate(e2V)) for r in rot]
    piv={}
    for r in rws:
        for p_ in sorted(piv,reverse=True):
            if r>>p_&1: r^=piv[p_]
        if r:
            p_=r.bit_length()-1
            for q in list(piv):
                if piv[q]>>p_&1: piv[q]^=r
            piv[p_]=r
    free=[k for k in range(22) if k not in piv]
    for f in free:
        coef=1<<f
        for p_,pr in piv.items():
            if pr>>f&1: coef|=1<<p_
        v=[0,0]
        for k in range(22):
            if coef>>k&1: v[0]^=e2V[k][0]; v[1]^=e2V[k][1]
        A.append(tuple(v))
    rows.append((c,lam,G,A))
import pickle; pickle.dump((rows,u,e1N,e2N,B,T),open('rows.pkl','wb'))
print("dims", set((len(r[3])) for r in rows))
