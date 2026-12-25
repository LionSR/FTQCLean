"""Numerical check of the Lean model of CheckGSJBound (one round of the GSJ d = 3 check with T
gates on 13 qubits, faults inserted after gates of gA / gB, the root reset (1 + X5)/2, partners
read out on +, T on the data, normalized by 1/64).

Prints, relative to the norm of the magic state, (wrong component, magic component):
* no fault: (0, 1), the ideal output is the magic state (CheckGSJBound.out_empty);
* single faults: wrong component 0 (CheckGSJBound.out_single);
* the two-fault set {X on qubit 3 at (true, 9), Y on qubit 7 at (false, 12)}: wrong component
  0.5, so CheckGSJBound.gsj_bound is not vacuous.
"""
import numpy as np, itertools
w = np.exp(1j*np.pi/4)
dq = [5,10,8,11,3,7,0]; pq=[1,2,4,6,9,12]
faces = [{0,1,2,3},{0,1,4,5},{0,2,4,6}]
def bits(n,k): return [(n>>i)&1 for i in range(k)]
CX = set()
gens=[sum(1<<i for i in f) for f in faces]
for m in range(8):
    v=0
    for j in range(3):
        if m>>j&1: v^=gens[j]
    CX.add(v)
allone=127
cs0=np.array([1.0 if x in CX else 0 for x in range(128)],complex)
cs1=np.array([1.0 if (x^allone) in CX else 0 for x in range(128)],complex)
mag=cs0+w**7*cs1
gA=[(1,0),(9,8),(6,7),(4,5),(2,3),(12,11),(3,1),(5,6),(9,12),(5,3),(9,10),(5,9)]
gB=gA[::-1]
def data(y): return sum(((y>>dq[i])&1)<<i for i in range(7))
N=1<<13
def cnot(v,c,t):
    idx=np.arange(N); src=idx ^ (((idx>>c)&1)<<t); return v[src]
def pauli(v,q,P):  # P in 'X','Y','Z' ; normal form i^k X^x Z^z, phase irrelevant
    idx=np.arange(N)
    if P=='Z': return v*(1-2*((idx>>q)&1))
    if P=='X': return v[idx^(1<<q)]
    if P=='Y': return 1j*pauli(pauli(v,q,'Z'),q,'X')
def run(faults):
    idx=np.arange(N); d=np.array([data(y) for y in idx])
    tdag=np.array([np.prod([np.conj(w) if (y>>dq[i])&1 else 1 for i in range(7)]) for y in idx])
    v=mag[d]*tdag
    def ins(b,n):
        nonlocal v
        for (bb,nn,q,P) in faults:
            if bb==b and nn==n: v=pauli(v,q,P)
    ins(True,0)
    for i,(c,t) in enumerate(gA):
        v=cnot(v,c,t); ins(True,i+1)
    v=0.5*(v+pauli(v,5,'X'))
    ins(False,0)
    for j,(c,t) in enumerate(gB):
        v=cnot(v,c,t); ins(False,j+1)
    out=np.zeros(128,complex)
    for y in idx: out[d[y]]+=v[y]
    tl=np.array([np.prod([w if (x>>i)&1 else 1 for i in range(7)]) for x in range(128)])
    return out*tl/64
def wrong(out):
    # code basis orthonormalize cs0, cs1
    B=np.array([cs0/np.linalg.norm(cs0), cs1/np.linalg.norm(cs1)])
    m=mag/np.linalg.norm(mag)
    perp=B[0]-np.vdot(m,B[0])*m; perp/=np.linalg.norm(perp)
    return abs(np.vdot(perp,out))/np.linalg.norm(mag), abs(np.vdot(m,out))/np.linalg.norm(mag)
print('ideal', wrong(run([])))
print('X3@(true,9)', wrong(run([(True,9,3,'X')])))
print('X7 last', wrong(run([(False,12,7,'X')])))
print('two', wrong(run([(True,9,3,'X'),(False,12,7,'X')])))
best=0
for q in [0,3,5,7,8,10,11]:
  for P in 'XYZ':
    r=wrong(run([(True,9,3,'X'),(False,12,q,P)]))[0]
    if r>best: best=r; arg=(q,P)
print('best second fault before T', best, arg)
