"""Exact check of the dual certificate for R_g(U) >= 1, U = I - 2|1,2><1,2| on C^2 (x) C^3.

Needs only sympy. Reads certificate_Rg.json (rational Q, R, Y) and checks, in exact arithmetic:
  Q >= 0, R >= 0, W := Q^Gamma + R with Gamma the transpose on (R_B, B);
  Y (x) I - W >= 0 with Y on (R_A, R_B) and tr Y = 6;  tr(W rho(U)) = -1.
Then for every TP Choi state sigma (tr_out sigma = I/6) with rho(U) + t sigma separable across
R_A A : B R_B:  0 <= tr W(rho + t sigma) <= -1 + t tr((Y (x) I) sigma) = -1 + t, so t >= 1.
"""
import json, itertools, sympy as sp
c = json.load(open(__file__.rsplit('/', 1)[0] + '/certificate_Rg.json'))
basis = list(itertools.product(range(2), range(3), range(2), range(3)))   # (R_A, R_B, A, B)
idx = {t: i for i, t in enumerate(basis)}
def mat(entries):
    M = sp.zeros(36, 36)
    for i, j, x in entries: M[i, j] = sp.Rational(x)
    return M
Q, R = mat(c['Q']), mat(c['R'])
G = sp.zeros(36, 36)                       # partial transpose of Q on R_B and B
for i, t in enumerate(basis):
    for j, u in enumerate(basis):
        G[idx[(t[0], u[1], t[2], u[3])], idx[(u[0], t[1], u[2], t[3])]] = Q[i, j]
W = G + R
Y = sp.diag(*[sp.Rational(x) for x in c['Y_diag']])
# Choi vector of U: psi[ra,rb,a,b] = <a,b|U|ra,rb>/sqrt6 ; U = diag(1,1,1,1,1,-1)
psi = sp.Matrix([sp.Integer(1 if (t[0], t[1]) == (t[2], t[3]) else 0) * (-1 if t[2:] == (1, 2) else 1)
                 for t in basis]) / sp.sqrt(6)
rho = psi * psi.T
def psd(M):
    return all(sp.Rational(e) >= 0 for e in M.eigenvals())
print("Q = Q^T, R = R^T:", Q == Q.T, R == R.T)
print("Q >= 0:", psd(Q), " R >= 0:", psd(R))
print("Y (x) I - W >= 0:", psd(sp.kronecker_product(Y, sp.eye(6)) - W), " tr Y =", Y.trace())
print("tr(W rho(U)) =", sp.simplify((W * rho).trace()))
