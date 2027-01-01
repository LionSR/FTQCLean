"""Rigorous check of (*) for one fixed c (q = 5, 6, 7: c = 24, 35, 48) with a sharper pairing
constant (docs/research/quantum-hamming/qhb_qudit_uniform.md, section 8).  Exact rationals; sqrt-free.

Two valid bounds on theta = N(M-1)/N(M) are computed, and the smaller is used.  Sources are the
r = s+1 mod 2, 0 <= r <= s-1, with R1(r) = (s-r)(c-1)/(2(r+1)) and
R2(r) >= 2 r c mu_r / ((c-1)(s-r+1)), where mu_r = (m - j_r)/(j_r + 1) is exact in region I and
bounded below uniformly in t in region II.
  theta_semi   (better ratio): each source goes to the target of its larger ratio; theta is the
               largest total contribution 1/R that a target receives.
  theta_split  (fractional split, section 8): source r sends the fraction R1/(R1+R2) to r+1 and
               R2/(R1+R2) to r-1, loading each with 1/(R1+R2) (r = 0: all to r+1, load 1/R1);
               theta is the largest load of a target.
For s > S2 (region II) the analogues use r = y s, y on a grid:
  theta_big        theta <= 2/min(R1(r_a), R2(r_a)) at a threshold r_a = y s (any y is valid);
  theta_big_split  theta <= 2/min_r(R1 + R2), with R1 >= R1(y_b) and R2 >= R2(y_a) on each
                   [y_a, y_b].
Regions as in qudit_uniform_proof.py.  Usage: python3 qudit_uniform_sharp.py c T S2 intervals
"""
import sys
from fractions import Fraction as Fr

c = int(sys.argv[1]); T = int(sys.argv[2]); S2 = int(sys.argv[3]); NI = int(sys.argv[4])
beta = Fr(5, 2)
YS = [Fr(k, 200) for k in range(1, 200)]


def theta_semi(s, mu, tn=None):
    """mu: a lower bound for (m-j)/(j+1) valid for every source; with tn = (t, n) the exact
    value (m - j_r)/(j_r + 1) of each source is used instead (and absent sources skipped)."""
    contrib = {}
    for r in range(0, s):
        if (r - s - 1) % 2:
            continue
        mr = mu
        if tn is not None:
            t, n = tn
            m, M = n - s - 1, 2 * t - s
            if r > M - 1:
                continue
            jr = (M - 1 - r) // 2
            mr = Fr(m - jr, jr + 1)
        R1 = Fr((s - r) * (c - 1), 2 * (r + 1))
        R2 = Fr(2 * r * c, (c - 1) * (s - r + 1)) * mr if r >= 1 else Fr(0)
        key = r + 1 if R1 >= R2 else r - 1
        contrib[key] = contrib.get(key, 0) + 1 / max(R1, R2)
    return max(contrib.values())


def theta_split(s, mu, tn=None):
    """Fractional split: source r sends the fraction R1/(R1+R2) of its mass to the target r+1
    and R2/(R1+R2) to r-1, so it loads each target with 1/(R1+R2) (r = 0: all to r+1, load
    1/R1).  theta is the largest load of a target (the sum over its two neighbours)."""
    load = {}
    for r in range(0, s):
        if (r - s - 1) % 2:
            continue
        mr = mu
        if tn is not None:
            t, n = tn
            m, M = n - s - 1, 2 * t - s
            if r > M - 1:
                continue
            jr = (M - 1 - r) // 2
            mr = Fr(m - jr, jr + 1)
        R1 = Fr((s - r) * (c - 1), 2 * (r + 1))
        if r == 0:
            load[1] = load.get(1, 0) + 1 / R1
            continue
        R2 = Fr(2 * r * c, (c - 1) * (s - r + 1)) * mr
        for key in (r - 1, r + 1):
            load[key] = load.get(key, 0) + 1 / (R1 + R2)
    return max(load.values())


def theta_big_split(mu, x0, x1):
    """s > S2, fractional split: theta <= 2 / min_r (R1 + R2), with r = y s and y on a grid:
    on [y_k, y_k+1], R1 >= R1(y_k+1) and R2 >= R2(y_k)."""
    ys = [Fr(0)] + YS + [Fr(1)]
    best = None
    for ya, yb in zip(ys, ys[1:]):
        R1 = (1 - yb) * (c - 1) / (2 * (yb + Fr(1, S2)))
        R2 = Fr(0)
        if ya > 0:
            den = 2 - x0 * (1 + ya) + Fr(1, T)
            if den <= 0:
                continue                      # no source has r >= ya s
            my = max(mu, (6 - x1 * (1 - ya)) / den)
            R2 = 2 * ya * c * my / ((c - 1) * (1 - ya + Fr(1, S2)))
        v = R1 + R2
        best = v if best is None or v < best else best
    return 2 / best


def theta_big(mu, x0=None, x1=None):
    """s > S2.  For r >= y s, (m-j)/(j+1) >= (6 - x(1-y))/(2 - x(1+y) + 1/T) (if positive;
    otherwise no source has r >= y s)."""
    best = None
    for y in YS:
        R1 = (1 - y) * (c - 1) / (2 * (y + Fr(1, S2)))
        my = mu
        if x0 is not None:
            den = 2 - x0 * (1 + y) + Fr(1, T)
            if den <= 0:
                v = R1
                best = v if best is None or v > best else best
                continue
            my = max(mu, (6 - x1 * (1 - y)) / den)
        R2 = 2 * y * c * my / ((c - 1) * (1 - y + Fr(1, S2)))
        v = min(R1, R2)
        best = v if best is None or v > best else best
    return 2 / best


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
            m = rho - rhs(rho, kappa, min(theta_semi(s, mu, (t, n)), theta_split(s, mu, (t, n))))
            assert m > 0, ("region I fails", t, s, float(m))
            worst = m if worst is None or m < worst else worst
    return worst


def region2():
    worst = None
    xs = [Fr(2 * i, NI) for i in range(NI + 1)]
    for x0, x1 in zip(xs, xs[1:]):
        rho = (1 - Fr(c + 1) / (4 * c - (c + beta) * x1)) ** 2
        kap = c * (6 - x0) / (2 - x0)
        mu = 1 + 4 / (2 - x0 + Fr(1, T))
        lo = max(1, int(x0 * T) + 1)
        th = min(theta_big(mu, x0, x1), theta_big_split(mu, x0, x1))
        if lo <= S2:
            th = max([th] + [min(theta_semi(s, mu), theta_split(s, mu))
                             for s in range(lo, S2 + 1)])
        m = rho - rhs(rho, kap, th)
        assert m > 0, ("region II fails", float(x0), float(x1), float(m))
        worst = m if worst is None or m < worst else worst
    return worst


if __name__ == "__main__":
    print("c =", c, "T =", T, "S2 =", S2, "intervals =", NI, flush=True)
    print("region I ok, worst margin", float(region1()), flush=True)
    print("region II ok, worst margin", float(region2()), flush=True)
