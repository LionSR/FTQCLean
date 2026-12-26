"""Discrete-Wigner thresholds for the depolarized qutrit gate U = diag(1, xi, xi^8), xi = e^{2 pi i/9}.

Phase-point operators: Gross's construction for odd d, A_u = D_u A_0 D_u^dagger,
A_0 = (1/d) sum_a D_a, with D_(a1,a2) = w^{-2^{-1} a1 a2} Z^a1 X^a2.
Prints: the distinct values of tr(A_u U A_v U^dagger), the gate threshold eps*,
the state threshold delta_max of U|+>, and the mana of Wang-Wilde-Su's D_p o T at a few p.
"""
import itertools
import numpy as np

d = 3
w = np.exp(2j * np.pi / 3)
X = np.roll(np.eye(d), 1, axis=0)
Z = np.diag([w**k for k in range(d)])


def D(a1, a2):
    return w ** (-(2 * a1 * a2) % 3) * np.linalg.matrix_power(Z, a1) @ np.linalg.matrix_power(X, a2)


A0 = sum(D(a1, a2) for a1 in range(d) for a2 in range(d)) / d
A = {u: D(*u) @ A0 @ D(*u).conj().T for u in itertools.product(range(d), repeat=2)}
xi = np.exp(2j * np.pi / 9)
U = np.diag([1, xi, xi**8])
vals = sorted({round(float(np.real(np.trace(A[u] @ U @ A[v] @ U.conj().T))), 9) for u in A for v in A})
c = np.cos(np.pi / 9)
print("distinct tr(A_u U A_v U^+):", vals)
print("closed forms:", 1 - 2 * c, 1 + 2 * np.cos(4 * np.pi / 9), 1 + 2 * np.cos(2 * np.pi / 9))
m = min(vals) / d
eps = -m / (-m + 1 / d**2)
print("eps* =", eps, "=", (6 * c - 3) / (6 * c - 2))
plus = np.ones(d) / np.sqrt(d)
psi = U @ plus
wmin = min(np.real(np.vdot(psi, A[u] @ psi)) / d for u in A)
dmax = -wmin / (-wmin + 1 / d**2)
print("delta_max =", dmax, " 3 delta/(1+2 delta) =", 3 * dmax / (1 + 2 * dmax))
print("Prakash-Saha delta*=0.353 -> eps =", 3 * 0.353 / (1 + 2 * 0.353))
T = np.diag([xi, 1, xi**-1])
P = [np.linalg.matrix_power(X, i) @ np.linalg.matrix_power(Z, j) for i in range(d) for j in range(d)]
for p in (0.62, 0.64, 0.6445, 0.6446, 8 * eps / 9):
    def ch(r):
        r = T @ r @ T.conj().T
        return (1 - p) * r + p / 8 * sum(Q @ r @ Q.conj().T for Q in P[1:])
    mana = max(np.log(sum(abs(np.real(np.trace(A[u] @ ch(A[v])))) / d for u in A)) for v in A)
    print(f"WWS D_p o T: p = {p:.5f}  mana = {mana:.6f}")
