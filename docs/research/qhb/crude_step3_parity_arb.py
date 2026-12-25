"""Certified, log-free Step 3 within each parity class for t >= T (qhb_crude_route.md, Section 14).

At n0 = 6t - 1, with x = s/t, e = 1/t, delta = s mod 2, b = (s + delta)/2:
  N = t(6 - x - e),  R = 3t(5 - x) exactly,  R' = R - 6 = 3t(5 - x - 2e),  q = (t - b)/R.
E(s+2)/E(s) <= f1 f2 4 f4 f5 f6, with
  f1 = (1 - 1/(6 - x))^2       [w(N-2,t)/w(N,t) <= (1 - t/N)^2 <= f1, as t/N >= 1/(6-x)]
  f2 = 1 + e/12                                   [R'/(R'-t) (R-t)/R]
  f4 = (1 - x/2) / (3(5 - x - 2e)) / (1 - (x + e)/(5 - x - 2e))
                                                   [(t-b)/R' (R/R')^b, (1+y)^b <= 1/(1 - b y)]
  f5 = 1 + q0 + 2 min(1, a kappa),  q0 = (1 - x/2)/(3(5 - x)),  a = sqrt(q0)
       min(1, a) (even s);  min(1, a + (1-a_low)^(s+1)/(s+1)), s+1 >= max(6, x T) (odd s)
       [from Pe' = a Po + (1-a)^(s+1) and Po >= s + 1; a_low = a at the right end]
                                                   [P(s+2,q') <= P(s+2,q) <= (1+q) P + 2 P_other]
  f6 = (1 - 4/(18 - 5x - 5e... see code))^-4     [Lambda, ubar_{s+1} = t/(3 n0 - 5s - 3)]
f2, f4, f6 increase in e (f1, f5 do not depend on e), so e = 1/T is the worst case for t >= T.
In x: f6 and the 1/(1 - ...) part of f4 increase; f1, (1-x/2)/(3(5-x-2e)) and f5 decrease
(f5 because q0 and a = sqrt(q0) decrease in x; the 1/(s+1) term is fixed per interval).
Certified grid: on [x_a, x_b], the bound is <= dec(x_a) * inc(x_b).  Usage: python3 ... T K
"""
from flint import arb, fmpq, ctx
import sys

ctx.prec = 200


def q(p, r=1):
    return arb(fmpq(p, r))


def factors(x, e, odd, ex=6, alow=None):
    f1 = (1 - 1 / (6 - x)) ** 2          # >= (1 - t/N)^2 since t/N = 1/(6-x-e) >= 1/(6-x)
    f2 = 1 + e / 12
    f4a = (1 - x / 2) / (3 * (5 - x - 2 * e))
    f4b = 1 / (1 - (x + e) / (5 - x - 2 * e))
    q0 = (1 - x / 2) / (3 * (5 - x))
    a = q0.sqrt() if q0 > 0 else q(0)
    if odd:
        # P_other / Po = a + (1 - a)^(s+1) / Po <= a + (1 - a)^(s+1)/(s+1), s + 1 >= ex,
        # and a >= alow on the interval (alow = a at its right end)
        al = a if alow is None else alow
        ak = a + (1 - al) ** ex / ex
        m = ak if ak < 1 else q(1)
    else:
        m = a
    f5 = 1 + q0 + 2 * m
    f6 = 1 / (1 - 4 / (18 - 5 * x - 6 * e)) ** 4      # ubar_{s+1} = t/(18t - 5s - 6)
    return f1, f2, f4a, f4b, f5, f6


def check(T, K):
    e = q(1, T)
    worst = None
    for odd in (False, True):
        for i in range(K):
            xa, xb = q(2 * i, K), q(2 * (i + 1), K)
            # odd s = xt >= x_a T, so s + 1 >= max(6, floor(x_a T) + 1): eps is smaller
            ex = max(6, (2 * i * T) // K + 1)
            fb = factors(xb, e, odd, ex)
            qb = (1 - xb / 2) / (3 * (5 - xb))
            alow = qb.sqrt() if qb > 0 else q(0)
            fa = factors(xa, e, odd, ex, alow)
            # decreasing in x: f1, f4a, f5 (evaluate at xa); increasing: f4b, f6 (at xb)
            u = (fa[0] * fa[1] * 4 * fa[2] * fb[3] * fa[4] * fb[5]).upper()
            worst = u if worst is None or u > worst else worst
    return worst


if __name__ == "__main__":
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    w = check(T, K)
    print("certified: E(s+2)/E(s) <=", w.str(8, radius=False), "for all t >=", T,
          "and 4 <= s <= 2t - 2;  < 1:", w < 1)


def bases(T):
    """Upper bounds, valid for all t >= T, for E(4) and E(5) at n0 (Lean form, Section 14)."""
    t = q(T)
    lam = lambda s: [((14 * t - 1 - 5 * sg) / (18 * t - 1 - 5 * sg)) ** 2 for sg in range(1, s)]
    # s = 4: b = 2, R = 3(5t - 4), q = (t - 2)/R < 1/15, Pe(4, q) = 1 + 10 q + 5 q^2
    g4 = (6 * t - 1) / (5 * t - 1) * q(15, 14) * q(5, 6) ** 3 * (15 * t - 12) / (14 * t - 12)
    g4 *= 16 * t * (t - 1) / (9 * (5 * t - 4) ** 2) * (1 + q(10, 15) + q(5, 225))
    for f in lam(4):
        g4 /= f
    # s = 5: b = 3, R = 15(t - 1), F(3) = t(t-2)/(3375 (t-1)^2) <= 1/3375,
    #        q = (t - 3)/R < 1/15, Po(5, q) = 6 + 20 q + 6 q^2
    g5 = (6 * t - 1) / (5 * t - 1) * q(15, 14) * q(5, 6) ** 4 * 15 * (t - 1) / (14 * t - 15)
    g5 *= 32 * q(1, 3375) * (6 + q(20, 15) + q(6, 225))
    for f in lam(5):
        g5 /= f
    return g4, g5


if __name__ == "__main__":
    g4, g5 = bases(T)
    print("certified bases for t >=", T, ": E(4) <=", g4.str(8), " E(5) <=", g5.str(8),
          " both < 1:", g4 < 1 and g5 < 1)
