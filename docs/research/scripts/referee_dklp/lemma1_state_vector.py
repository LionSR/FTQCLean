# Independent state-vector test of Lemma 1 (both sectors) on the Steane code: 7 data, 3 X-check ancillas (a), 3 Z-check ancillas (b).
import numpy as np, random
rnd=random.Random(7)
n=13; I=np.arange(1<<n)
def bit(k): return (I>>k)&1
def Xo(k,s): return s[I^(1<<k)]
def Zo(k,s): return s*(1-2*bit(k))
def CX(c,t,s): return s[np.where(bit(c)==1, I^(1<<t), I)]
def H(k,s): return (s[I&~(1<<k)] + (1-2*bit(k))*s[I|(1<<k)])/np.sqrt(2)
def CCZ(a,b,c,s): return s*(1-2*(bit(a)&bit(b)&bit(c)))
def CCX(a,b,c,s): return s[np.where((bit(a)&bit(b))==1, I^(1<<c), I)]
D=list(range(7)); A=[7,8,9]; B=[10,11,12]
rows=[[3,4,5,6],[1,2,5,6],[0,2,4,6]]       # Hamming checks (X and Z)
# code state: random logical state of Steane code, ancillas |0>
psi=np.zeros(1<<n,complex)
for x in range(1<<7):
    if all(sum((x>>q)&1 for q in r)%2==0 for r in rows): psi[x]=1     # |0_L>-ish support: Z-checks satisfied
# project onto X-checks +1
for r in rows:
    m=sum(1<<q for q in r); psi=(psi+psi[I^m])/2
psi/=np.linalg.norm(psi)
L1=psi.copy()
for q in D: L1=Xo(q,L1)                    # X_L
al,be=rnd.random(),rnd.random()
psi=(al*psi+np.exp(1j*be)*L1); psi/=np.linalg.norm(psi)
def run(rate):
    st=psi.copy(); X=[0]*n; Z=[0]*n
    def pauli(st,k,a,b):
        X[k]^=a; Z[k]^=b
        if b: st=Zo(k,st)
        if a: st=Xo(k,st)
        return st
    def noise(st,qs):
        for k in qs:
            if rnd.random()<rate: st=pauli(st,k,rnd.randrange(2),rnd.randrange(2))
        return st
    st=noise(st,D)                              # errors before the round
    for k in A: st=H(k,st)                      # prepare |+>
    st=noise(st,A)
    order=[list(zip(A,[r[i] for r in rows])) for i in range(4)]
    for layer in order:                         # CNOT a -> data, interleaved, faults in between
        for a,t in layer: st=CX(a,t,st); X[t]^=X[a]; Z[a]^=Z[t]
        st=noise(st,D+A)
    for k in A: st=H(k,st); X[k],Z[k]=Z[k],X[k]
    st=noise(st,D+A)
    for (a,a2,f) in [(7,8,6),(8,9,2),(7,9,5)]:  # CCZ updates; data targets may carry X/Z errors
        st=CCZ(a,a2,f,st); Z[f]^=X[a]&X[a2]; st=noise(st,D+A)
    st=noise(st,B)                              # b prepared |0> (faults)
    for i in range(4):
        for b,r in zip(B,rows): c=r[i]; st=CX(c,b,st); X[b]^=X[c]; Z[c]^=Z[b]
        st=noise(st,D+B)
    for (b,b2,f) in [(10,11,6),(11,12,1),(10,12,4)]:
        st=CCX(b,b2,f,st); X[f]^=X[b]&X[b2]; st=noise(st,D+B)
    ref=psi
    for k in range(n):
        if Z[k]: ref=Zo(k,ref)
        if X[k]: ref=Xo(k,ref)
    return abs(abs(np.vdot(ref,st))-1)<1e-9
res=[run(r) for r in [0.0]*5+[0.05]*100+[0.2]*100+[0.5]*50]
print("state equals frame prediction (up to phase):",sum(res),"/",len(res))
