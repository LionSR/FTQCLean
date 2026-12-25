import numpy as np
# qubits: d1 d2 r  (r = fresh record cell for the syndrome Z1 Z2, measured by two CNOTs d1->r, d2->r)
I=np.eye(2); X=np.array([[0,1],[1,0]]); Z=np.diag([1,-1])
def kron(*a):
    out=np.array([[1.0]])
    for m in a: out=np.kron(out,m)
    return out
def cnot(c,t,n=3):
    U=np.zeros((2**n,2**n))
    for s in range(2**n):
        b=[(s>>(n-1-k))&1 for k in range(n)]
        if b[c]: b[t]^=1
        U[int(''.join(map(str,b)),2),s]=1
    return U
M = cnot(1,2) @ cnot(0,2)          # ideal syndrome extraction into r
eta = 0.1
F1 = eta*kron(I,X,I)               # fault path in class s=1 (X2 before extraction)
F0 = eta*kron(Z,I,I)               # fault path in class s=0 (Z1 before extraction)
Y1, Y0 = M@F1, M@F0
# worst case over inputs with the record cell fresh (|0>): restrict to r=0 subspace
P = np.zeros((8,4)); 
for i,s in enumerate([0b000,0b010,0b100,0b110]): P[s,i]=1
A1, A0 = Y1@P, Y0@P
n = lambda A: np.linalg.norm(A,2)
print("||Y0||, ||Y1|| =", n(A0), n(A1))
print("operator norm of the sum      :", n(A0+A1))
print("quadrature bound sqrt(sum^2)  :", np.sqrt(n(A0)**2+n(A1)**2))
x = np.zeros(4); x[0]=x[1]=1/np.sqrt(2)     # (|00>+|01>)/sqrt2: superposed syndrome
print("on (|00>+|01>)/sqrt2: ||Y0 x + Y1 x|| =", np.linalg.norm((A0+A1)@x),
      " ||Y0 x||^2+||Y1 x||^2 sqrt =", np.sqrt(np.linalg.norm(A0@x)**2+np.linalg.norm(A1@x)**2))
x = np.zeros(4); x[0]=1                       # codespace-like input |00>: definite syndrome
print("on |00>: ||sum|| =", np.linalg.norm((A0+A1)@x), " quadrature =",
      np.sqrt(np.linalg.norm(A0@x)**2+np.linalg.norm(A1@x)**2))
