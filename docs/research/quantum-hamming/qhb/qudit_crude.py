"""The crude route for qudits (docs/research/quantum-hamming/qhb_qudit.md).

Local dimension q, Paulis per site q^2, Krawtchouk with c = q^2 - 1.
  V = sum_{i<=t} c^i C(n,i),  L(s) = sum_{k<=t} K_k(s)  (c-ary),
  B_q(n,s) = sum_{j,r: s+r+2j<=2t} C(n-s,j) C(s,r) (q^2-2)^r 2^(s-r) c^j   (crude count).
The crude inequality is V B_q(n,s) <= L(s)^2 for 1 <= s <= 2t.
Usage: python3 qudit_crude.py q t [t ...]  -> failures in [4t+1, 5t] and worst ratio at 4t+1.
"""
from math import comb, sqrt
from fractions import Fraction as Fr
import sys


def kraw(c, n, j, i):
    return sum((-1) ** m * c ** (j - m) * comb(i, m) * comb(n - i, j - m) for m in range(j + 1))


def L(c, n, t, s):
    return sum(kraw(c, n, k, s) for k in range(t + 1))


def V(c, n, t):
    return sum(c ** i * comb(n, i) for i in range(t + 1))


def B(q, n, t, s):
    c = q * q - 1
    return sum(comb(n - s, j) * comb(s, r) * (q * q - 2) ** r * 2 ** (s - r) * c ** j
               for j in range(t + 1) for r in range(s + 1) if s + r + 2 * j <= 2 * t)


def ok(q, n, t):
    c = q * q - 1
    v = V(c, n, t)
    return all(v * B(q, n, t, s) <= L(c, n, t, s) ** 2 for s in range(1, 2 * t + 1))


def nu_star(q):
    """Asymptotic n/t at which the first root of L_t (= K_t(s-1; n-1)) reaches s = 2t."""
    c = q * q - 1
    f = lambda tau: c / (c + 1) - ((c - 1) / (c + 1)) * tau - (2 / (c + 1)) * sqrt(c * tau * (1 - tau)) - 2 * tau
    lo, hi = 1e-9, 0.5
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return 1 / lo


if __name__ == "__main__":
    q = int(sys.argv[1])
    c = q * q - 1
    print("q = %d: asymptotic nu* = %.4f" % (q, nu_star(q)))
    for t in map(int, sys.argv[2:]):
        fails = [n for n in range(4 * t + 1, 5 * t + 1) if not ok(q, n, t)]
        n = 4 * t + 1
        v = V(c, n, t)
        worst = max((float(Fr(v * B(q, n, t, s), L(c, n, t, s) ** 2)) if L(c, n, t, s) else 1e9)
                    for s in range(1, 2 * t + 1))
        print("t=%d failures in [4t+1, 5t]: %s; worst V B/L^2 at n = 4t+1: %.4f"
              % (t, fails, worst), flush=True)
