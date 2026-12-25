# excuse property in d dimensions, qubits on 2-faces, for three rules: toom (each face alone: both forward edges marked), pair (pairs up the forward edges), strict (pairs only at vertices without backward edges)
import numpy as np, itertools, sys
rng=np.random.default_rng(3)
def test(d,L,rule,p,q,T):
    pairs=list(itertools.combinations(range(d),2)); sh=(L,)*d; ax=tuple(range(d)); I=np.eye(d,dtype=int)
    roll=lambda a,v: np.roll(a,tuple(v),axis=ax)
    def bd(E):
        s=[np.zeros(sh,bool) for _ in range(d)]
        for f,(i,j) in zip(E,pairs): s[i]^=f^roll(f,I[j]); s[j]^=f^roll(f,I[i])
        return s
    def vs(s):
        a=np.zeros(sh,bool)
        for i in range(d): a|=s[i]|roll(s[i],I[i])
        return a
    D=[0*I[0]]+[I[i] for i in range(d)]+[I[i]+I[j] for i,j in pairs]
    E=[np.zeros(sh,bool) for _ in pairs]; A=np.zeros(sh,bool); viol=n=0
    for t in range(T):
        N=[rng.random(sh)<p for _ in pairs]; M=[rng.random(sh)<q for _ in range(d)]
        E1=[a^b for a,b in zip(E,N)]; s=[a^b for a,b in zip(bd(E1),M)]
        neg=np.zeros(sh,bool)
        for i in range(d): neg|=roll(s[i],I[i])
        if rule=="toom": F=[s[i]&s[j] for i,j in pairs]
        else:
            F=[np.zeros(sh,bool) for _ in pairs]; last=-np.ones(sh,int); ok=np.ones(sh,bool) if rule=="pair" else ~neg
            for i in range(d):
                m=s[i]&ok
                for k in range(i):
                    hit=m&(last==k); F[pairs.index((k,i))]|=hit; last[hit]=-1; m=m&~hit
                last[m]=i
        bad=vs(M)
        for f,(i,j) in zip(N,pairs):
            for v in (0*I[0],I[i],I[j],I[i]+I[j]): bad|=roll(f,v)
        Fl=np.zeros(sh,bool)
        for v in D: Fl|=roll(bad,v)
        E=[a^b for a,b in zip(E1,F)]; A1=vs(bd(E))|Fl; W=A1&~Fl; n+=W.sum()
        for i in range(d):
            ok=np.zeros(sh,bool)
            for v in D:
                if v[i]==0: ok|=roll(A,v)
            viol+=(W&~ok).sum()
        ok=np.zeros(sh,bool)
        for v in D[1:]: ok|=roll(A,v)
        viol+=(W&~ok).sum(); A=A1
    return n,viol
for d,L in ((3,7),(4,5),(4,6),(5,4)):
    for rule in ("toom","pair","strict"):
        n=v=0
        for p,q in ((.0005,.0),(.002,.002),(.01,.0),(.0,.01),(.03,.03)):
            a,b=test(d,L,rule,p,q,60); n+=a; v+=b
        # dense random start without noise is covered by the first rounds after a big error: do it explicitly
        print("d",d,"L",L,rule,"points",n,"violations",v,flush=True)
