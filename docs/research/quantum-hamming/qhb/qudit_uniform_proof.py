"""Rigorous check of (*) at c = 63, n = 4t + 1, for every t >= 1, 1 <= s <= 2t - 1
(docs/research/quantum-hamming/qhb_qudit_uniform.md, section 7).  Exact rational arithmetic throughout;
square roots are bounded below by rationals (isqrt), so every theta used is an upper bound.

  (*)  rho >= (c+1)(1-rho)(1+theta)/(kappa-1) + (2-rho) theta

Region I  : t <= T, every s: exact rho, kappa, mu, theta.
Region II : t >  T: x = s/t in [0, 2]; t-uniform bounds
            rho >= rho_inf(x) = (1 - (c+1)/(4c - (c+beta) x))^2          (decreasing in x)
            kappa >= c (6 - x)/(2 - x)                                   (increasing in x)
            mu >= 1 + 4/(2 - x + 1/T)                                    (increasing in x)
            theta <= max(2/sqrt(c mu g), 2/(c-1)), g = (s-1)/(2s) (s >= 3), with
            s = 1, 2 and 3 <= s <= S1 treated with their own theta, and g >= (1 - 1/S1)/2
            for s > S1; on each x-interval [x0, x1] the right side is bounded using x0 for
            kappa, mu and x1 for rho.
Usage: python3 qudit_uniform_proof.py [c] [T] [S1] [intervals]
"""
import sys
from fractions import Fraction as Fr
from math import isqrt

c = int(sys.argv[1]) if len(sys.argv) > 1 else 63
T = int(sys.argv[2]) if len(sys.argv) > 2 else 60
S1 = int(sys.argv[3]) if len(sys.argv) > 3 else 40
NI = int(sys.argv[4]) if len(sys.argv) > 4 else 2000
beta = Fr(5, 2)
SC = 10 ** 12


def sqrt_lo(y):
    """A rational lower bound for sqrt(y), y > 0 rational."""
    return Fr(isqrt(int(y * SC * SC)), SC)


def theta_s(s, mu):
    if s == 1:
        return Fr(2, c - 1)
    if s == 2:
        return Fr(4, c - 1)
    g = Fr(s - 1, 2 * s)
    return max(2 / sqrt_lo(c * mu * g), Fr(2, c - 1))


def rhs(rho, kappa, th):
    return (c + 1) * (1 - rho) * (1 + th) / (kappa - 1) + (2 - rho) * th


def region1():
    worst = None
    for t in range(1, T + 1):
        n = 4 * t + 1
        for s in range(1, 2 * t):
            u = Fr(t) / (c * n - (c + beta) * s + beta)
            rho = (1 - (c + 1) * u) ** 2
            kappa = Fr(c * (2 * n - 2 * t - s - 1), 2 * t - s)
            mu = Fr(6 * t + 1 - s, 2 * t + 1 - s)
            m = rho - rhs(rho, kappa, theta_s(s, mu))
            assert m > 0, ("region I fails", t, s, float(m))
            worst = m if worst is None or m < worst else worst
    return worst


def rho_inf(x):
    return (1 - Fr(c + 1) / (4 * c - (c + beta) * x)) ** 2


def kappa_inf(x):
    return c * (6 - x) / (2 - x)


def mu_T(x):
    return 1 + 4 / (2 - x + Fr(1, T))


def region2():
    worst = None
    xs = [Fr(2 * i, NI) for i in range(NI + 1)]
    gS = Fr(S1 - 1, 2 * S1)
    for x0, x1 in zip(xs, xs[1:]):
        rho, kap, mu = rho_inf(x1), kappa_inf(x0), mu_T(x0)
        ths = [Fr(2, c - 1), Fr(4, c - 1),
               max(2 / sqrt_lo(c * mu * gS), Fr(2, c - 1))]           # s = 1, 2, s > S1
        # 3 <= s <= S1 with s = x t > x0 T (t > T)
        lo = max(3, int(x0 * T) + 1)
        ths += [max(2 / sqrt_lo(c * mu * Fr(s - 1, 2 * s)), Fr(2, c - 1))
                for s in range(lo, S1 + 1)]
        th = max(ths)
        m = rho - rhs(rho, kap, th)
        assert m > 0, ("region II fails", float(x0), float(x1), float(m))
        worst = m if worst is None or m < worst else worst
    return worst


if __name__ == "__main__":
    print("c =", c, "T =", T, "S1 =", S1, "intervals =", NI)
    print("region I  (t <= T) ok, worst margin", float(region1()))
    print("region II (t >  T) ok, worst margin", float(region2()))
