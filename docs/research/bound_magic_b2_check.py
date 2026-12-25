"""Computer-assisted check that B_2 = STAB_2 (arXiv:2611.34872, Theorem 1 (vi), n = 2).

B_2 is the convex hull of the outputs E(rho) of PPT Pauli channels E on two qubits. A facet
b + a.r >= 0 of STAB_2 (r the Pauli vector of a state) holds on all of B_2 iff the operator
b*1 + sum_P a_P lambda_P P is positive semidefinite for every PPT Pauli channel with Pauli
eigenvalues lambda; this operator is affine in the channel, so it suffices to check the
vertices of the PPT polytope. Both the facet set and the vertex set are invariant under the
two-qubit Clifford group, which acts by conjugation on the operator, so one facet per orbit
suffices.

Steps: (1) the 60 pure stabilizer states and the 22320 facets of STAB_2 (cdd, integer data);
(2) the 8 Clifford orbits of facets; (3) the vertices of the PPT polytope (p >= 0, sum p = 1,
q >= 0 with q from Proposition 1), enumerated in floating point by cdd and rationalised, then
checked exactly to be feasible and extreme (rank 16); (4) for each orbit representative and
each vertex, all principal minors of the 4x4 operator are computed exactly in Q(i).

Not exact: the completeness of the vertex list in step (3) rests on floating-point double
description (qhull's halfspace intersection gives the same 252 vertices). Requires numpy,
scipy and pycddlib-standalone. Runs in about two minutes.
"""
import numpy as np, itertools
from scipy.optimize import linprog
I=np.eye(2);X=np.array([[0,1],[1,0]]);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1])
P1=[I,X,Y,Z]
def paulis(n):
    out=[];labels=[]
    for t in itertools.product(range(4),repeat=n):
        M=np.array([[1]])
        for k in t: M=np.kron(M,P1[k])
        out.append(M);labels.append(t)
    return out,labels
def stab_states(n):
    d=2**n
    H=np.array([[1,1],[1,-1]])/np.sqrt(2);S=np.diag([1,1j])
    gates=[]
    for q in range(n):
        for g in (H,S):
            M=np.array([[1]])
            for k in range(n): M=np.kron(M,g if k==q else I)
            gates.append(M)
    for c in range(n):
        for t in range(n):
            if c==t: continue
            M=np.zeros((d,d))
            for b in range(d):
                bits=[(b>>(n-1-k))&1 for k in range(n)]
                if bits[c]: bits[t]^=1
                bb=sum(bits[k]<<(n-1-k) for k in range(n)); M[bb,b]=1
            gates.append(M)
    v=np.zeros(d,complex);v[0]=1
    def key(v):
        i=np.argmax(np.abs(v)>1e-9); v=v*np.conj(v[i])/abs(v[i])
        return tuple(np.round(v,6))
    seen={key(v):v};frontier=[v]
    while frontier:
        nf=[]
        for v in frontier:
            for g in gates:
                w=g@v;k=key(w)
                if k not in seen: seen[k]=w;nf.append(w)
        frontier=nf
    return list(seen.values())
def pvec(rho,Ps): return np.array([np.trace(rho@P).real for P in Ps])
def setup(n):
    Ps,labels=paulis(n);St=stab_states(n)
    V=np.array([pvec(np.outer(s,s.conj()),Ps) for s in St])
    return Ps,labels,St,V
def mu_lp(tau,V):
    # maximize mu: sum c_i V_i[a] = mu tau[a] (a>0), sum c=1, c>=0
    N=V.shape[0];m=V.shape[1]
    A=np.zeros((m,N+1));A[:, :N]=V.T;A[1:,N]=-tau[1:];A[0,N]=0
    b=np.zeros(m);b[0]=1
    c=np.zeros(N+1);c[N]=-1
    r=linprog(c,A_eq=A,b_eq=b,bounds=[(0,None)]*N+[(0,None)],method='highs')
    return r.x[N], r.eqlin.marginals


import cdd, itertools
from fractions import Fraction as Fr

Ps, labels = paulis(2)
St = stab_states(2)
V60 = np.rint(np.array([pvec(np.outer(s, s.conj()), Ps) for s in St])[:, 1:]).astype(int)
F = np.rint(np.array(cdd.copy_inequalities(cdd.polyhedron_from_matrix(cdd.matrix_from_array(
    [[1] + list(map(int, v)) for v in V60], rep_type=cdd.RepType.GENERATOR))).array)).astype(int)
print("pure stabilizer states", len(V60), "facets of STAB_2", len(F))

I2 = np.eye(2); Hd = np.array([[1, 1], [1, -1]]) / np.sqrt(2); Sg = np.diag([1, 1j])
CN = np.array([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])
def sperm(U):
    M = np.zeros((16, 16))
    for i, P in enumerate(Ps):
        Q = U @ P @ U.conj().T
        for j, R in enumerate(Ps):
            c = np.trace(R @ Q).real / 4
            if abs(abs(c) - 1) < 1e-9: M[j, i] = round(c)
    return M
Gs = [sperm(U) for U in (np.kron(Hd, I2), np.kron(I2, Hd), np.kron(Sg, I2), np.kron(I2, Sg), CN)]
fset = {tuple(f) for f in F}; seen = set(); reps = []
for f in F:
    if tuple(f) in seen: continue
    reps.append(f); orb = {tuple(f)}; fr = [f]
    while fr:
        nf = []
        for g in fr:
            for M in Gs:
                a = (M @ np.concatenate([[0], g[1:]])).astype(int)
                h = np.concatenate([[g[0]], a[1:]])
                if tuple(h) not in orb: orb.add(tuple(h)); nf.append(h)
        fr = nf
    assert orb <= fset
    seen |= orb
print("facet orbits", len(reps))

def xz(l):
    return (np.array([1 if k in (1, 2) else 0 for k in l]), np.array([1 if k in (2, 3) else 0 for k in l]))
XZ = [xz(l) for l in labels]
theta = [(-1) ** int(x @ z) for x, z in XZ]
chi = [[(-1) ** int((x1 @ z2 + z1 @ x2) % 2) for (x2, z2) in XZ] for (x1, z1) in XZ]
Qm = [[Fr(sum(theta[a] * chi[v][a] * chi[a][b] for a in range(16)), 16) for v in range(16)]
      for b in range(16)]
rows = [[0] + [1 if w == v else 0 for w in range(16)] for v in range(16)]
rows += [[0] + [float(x) for x in Qm[b]] for b in range(16)] + [[-1] + [1] * 16]
mat = cdd.matrix_from_array(rows, rep_type=cdd.RepType.INEQUALITY); mat.lin_set = frozenset([32])
gens = cdd.copy_generators(cdd.polyhedron_from_matrix(mat)).array
Vr = [[Fr(x).limit_denominator(10000) for x in g[1:]] for g in gens]
def qv(p): return [sum(Qm[b][v] * p[v] for v in range(16)) for b in range(16)]
Af = np.array([[float(x) for x in r] for r in Qm])
for p in Vr:
    q = qv(p)
    assert sum(p) == 1 and min(p) >= 0 and min(q) >= 0
    tight = [np.eye(16)[v] for v in range(16) if p[v] == 0] + [Af[b] for b in range(16) if q[b] == 0]
    assert np.linalg.matrix_rank(np.array(tight + [np.ones(16)])) == 16
print("vertices of the PPT polytope", len(Vr), "(exactly feasible and extreme)")

PE = [[[(int(round(P[i, j].real)), int(round(P[i, j].imag))) for j in range(4)] for i in range(4)]
      for P in Ps]
def cdet(M):  # exact determinant over Q(i), entries (re, im)
    M = [[list(e) for e in r] for r in M]; n = len(M); d = (Fr(1), Fr(0))
    mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != [0, 0]), None)
        if piv is None: return (Fr(0), Fr(0))
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = (-d[0], -d[1])
        d = mul(d, M[c][c]); n2 = M[c][c][0] ** 2 + M[c][c][1] ** 2
        inv = (M[c][c][0] / n2, -M[c][c][1] / n2)
        for r in range(c + 1, n):
            f = mul(M[r][c], inv)
            for k in range(c, n):
                t = mul(f, M[c][k]); M[r][k] = [M[r][k][0] - t[0], M[r][k][1] - t[1]]
    return d
bad = 0
for f in reps:
    b0 = int(f[0]); a = [int(x) for x in f[1:]]
    for p in Vr:
        lam = [sum(p[v] * chi[v][P] for v in range(16)) for P in range(16)]
        M = [[(Fr(b0 if i == j else 0), Fr(0)) for j in range(4)] for i in range(4)]
        for k in range(15):
            c = a[k] * lam[k + 1]
            for i in range(4):
                for j in range(4):
                    re, im = PE[k + 1][i][j]
                    M[i][j] = (M[i][j][0] + c * re, M[i][j][1] + c * im)
        for sz in range(1, 5):
            for S in itertools.combinations(range(4), sz):
                D = cdet([[M[i][j] for j in S] for i in S])
                assert D[1] == 0
                bad += D[0] < 0
print("negative principal minors:", bad, "(0 means B_2 = STAB_2)")
