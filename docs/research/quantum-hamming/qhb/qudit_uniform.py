"""Uniform-in-q crude route for qudits (docs/research/quantum-hamming/qhb_qudit_uniform.md).

c = q^2 - 1, n >= 4t + 1, 1 <= s <= 2t.  Checks, exactly where possible:
  step   : the step inequality (S) B(s+1) <= rho_s B(s) and its sufficient form (*)
           with the per-source pairing constant theta (refined), on a grid;
  closed : (*) with the closed-form theta = max(2/sqrt(c mu g_s), ...) at n = 4t+1 (worst n),
           for the c in argv (monotone in c, so the smallest c suffices).
Usage: python3 qudit_uniform.py step | closed 63
"""
import sys
from fractions import Fraction as Fr
from math import comb, sqrt

BETA = Fr(5, 2)


def rho(c, n, t, s):
    u = Fr(t, 1) / (c * n - (c + BETA) * s + BETA)
    return (1 - (c + 1) * u) ** 2


def refined(c, n, t, s):
    """(rho, lhs of (*)) with theta from the per-source pairing, exact."""
    m, M = n - s - 1, 2 * t - s
    a = lambda j: c ** j * comb(m, j) if 0 <= j <= m else 0
    bt = lambda r: comb(s, r) * (c - 1) ** r * 2 ** (s - r) if 0 <= r <= s else 0
    contrib = {}
    for r in range(0, s + 1):
        if M - 1 - r < 0 or (M - 1 - r) % 2:
            continue
        j = (M - 1 - r) // 2
        R1 = Fr(bt(r + 1), bt(r)) if r + 1 <= s else Fr(0)
        R2 = Fr(bt(r - 1) * a(j + 1), bt(r) * a(j)) if r >= 1 and a(j + 1) else Fr(0)
        key = r + 1 if R1 >= R2 else r - 1
        contrib[key] = contrib.get(key, 0) + 1 / max(R1, R2)
    th = max(contrib.values()) if contrib else Fr(0)
    kap = Fr(c * (2 * n - 2 * t - s - 1), 2 * t - s)
    rh = rho(c, n, t, s)
    return rh, (c + 1) * (1 - rh) * (1 + th) / (kap - 1) + (2 - rh) * th


def closed_ok(c, n, t, s):
    mu = (n - t - (s + 1) / 2) / (t - (s - 1) / 2)
    if s == 1:
        th = 2 / (c - 1)
    elif s == 2:
        th = 4 / (c - 1)
    else:
        th = max(2 / sqrt(c * mu * (s - 1) / (2 * s)), 2 / (c - 1))
    kap = c * (2 * n - 2 * t - s - 1) / (2 * t - s)
    rh = float(rho(c, n, t, s))
    return (c + 1) * (1 - rh) * (1 + th) / (kap - 1) + (2 - rh) * th <= rh


if __name__ == "__main__":
    if sys.argv[1] == "step":
        worst = None
        for c in [24, 35, 48, 63, 80, 99, 120, 168, 255, 1000]:
            for t in list(range(1, 13)) + [20, 40]:
                for n in sorted({4 * t + 1, 4 * t + 2, 5 * t, 6 * t, 10 * t}):
                    if n < 4 * t + 1:
                        continue
                    for s in range(1, 2 * t):
                        rh, lhs = refined(c, n, t, s)
                        assert lhs <= rh, (c, t, n, s)
                        if worst is None or rh - lhs < worst[0]:
                            worst = (rh - lhs, c, t, n, s)
            print(c, "ok; worst margin so far", float(worst[0]), worst[1:], flush=True)
    else:
        c = int(sys.argv[2])
        ts = list(range(1, 40)) + [80, 160, 1000]
        fails = [(t, s) for t in ts for s in range(1, 2 * t) if not closed_ok(c, 4 * t + 1, t, s)]
        print(c, "closed-form (*) failures at n = 4t+1:", len(fails), fails[:5])
