"""Certified version of crude_closing.py (ball arithmetic, python-flint arb).

Every quantity is an arb ball that contains the true value.  A comparison `x < y` on arbs is
True only when it holds for every point of both balls, so each printed True is certified.
Usage: python3 crude_closing_arb.py [T0] [K]   (defaults 60, 4000)
"""
from flint import arb, fmpq, ctx
import sys

ctx.prec = 200


def q(p, r=1):
    return arb(fmpq(p, r))


def q_inf(x):
    return (1 - x / 2) / (3 * (5 - x))


def dec(x):
    qq = q_inf(x)
    return 2 * ((5 - x) / (6 - x)).log() + qq.log() + 2 * (1 + qq.sqrt()).log()


def inc(x):
    return x / (5 - x) - 4 * ((14 - 5 * x) / (18 - 5 * x)).log()


def phi_inf_bound(K):
    """Largest upper bound of 2 log 2 + dec(a) + inc(b) over the K intervals of [0, 2]."""
    c = 2 * q(2).log()
    worst = None
    for i in range(K):
        a, b = q(2 * i, K), q(2 * (i + 1), K)
        u = c + dec(a) + inc(b)
        hi = u.upper()
        if worst is None or hi > worst:
            worst = hi
    return worst


def eps(T0):
    t = q(T0)
    return 1 / (12 * t) + 2 / (3 * t) + q(4) / (9 * t) + (q(1) / 15).sqrt() * 2 / (3 * t) + 6 / t


def G4(T0):
    t = q(T0)
    f = (6 * t - 1) / (5 * t - 1) * q(15, 14) * q(5, 6) ** 3 * (15 * t - 12) / (14 * t - 12)
    f *= 16 * t * (t - 1) / (9 * (5 * t - 4) ** 2) * (1 + (q(1) / 15).sqrt()) ** 4
    for sg in (1, 2, 3):
        f /= ((14 * t - 1 - 5 * sg) / (18 * t - 1 - 5 * sg)) ** 2
    return f


def G5(T0):
    t = q(T0)
    f = (6 * t - 1) / (5 * t - 1) * q(15, 14) * q(5, 6) ** 4 * 15 * (t - 1) / (14 * t - 15)
    f *= 32 * t / (q(15) ** q(5, 2) * (t - 1)) * (1 + (q(1) / 15).sqrt()) ** 5
    for sg in (1, 2, 3, 4):
        f /= ((14 * t - 1 - 5 * sg) / (18 * t - 1 - 5 * sg)) ** 2
    return f


if __name__ == "__main__":
    T0 = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    M = phi_inf_bound(K)
    e = eps(T0)
    print("certified: max Phi_inf <=", M.str(10, radius=False))
    print("certified: eps(%d) in" % T0, e.str(10))
    print("certified: M + eps(T0) < 0:", M + e < 0)
    g4, g5 = G4(T0), G5(T0)
    print("certified: G4 in", g4.str(10), " G5 in", g5.str(10), " both < 1:", g4 < 1 and g5 < 1)
