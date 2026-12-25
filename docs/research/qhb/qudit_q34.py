"""The crude route at q = 4 (c = 15) and q = 3 (c = 8): what holds and what fails.

c = q^2 - 1, 1 <= s <= 2t.  Everything exact (integers / Fractions) except (*) with the
closed-form theta, which uses floats only for the square root.
  crude  c n-mode T    : max_s V B(s)/L(s)^2 and sign of L for t <= T
  lemma3 c beta T      : Lemma 3_c (P_k > 0 for k <= t, u_s <= ubar_s(beta)) at n = 4t+1
  step   c beta T      : the exact step inequality (S) B(s+1) <= rho_s B(s), rho from ubar(beta)
  star   c beta T      : (*) with theta = max(1/sqrt(c mu g_s), 4/(s(c-1)))
  limit  c beta        : (*) as t -> infinity, as a function of x = s/t (n = 4t+1)
"""
import sys
from fractions import Fraction as Fr
from math import comb, sqrt


def kraw(c, n, k, s):
    return sum((-1) ** j * c ** (k - j) * comb(s, j) * comb(n - s, k - j) for j in range(k + 1))


def L(c, t, n, s):
    return sum(kraw(c, n, k, s) for k in range(t + 1))


def B(c, t, n, s):
    tot = 0
    for r in range(s + 1):
        for j in range(n - s + 1):
            if s + r + 2 * j > 2 * t:
                break
            tot += comb(n - s, j) * comb(s, r) * (c - 1) ** r * 2 ** (s - r) * c ** j
    return tot


def V(c, t, n):
    return sum(c ** i * comb(n, i) for i in range(t + 1))


def P(c, a, b, k):
    return sum(c ** i * comb(a, i) * (-1) ** (k - i) * comb(b, k - i) for i in range(k + 1))


def ubar(c, t, n, s, beta):
    return Fr(t) / (c * n - (c + beta) * s + beta)


def rho(c, t, n, s, beta):
    return (1 - (c + 1) * ubar(c, t, n, s, beta)) ** 2


def star_margin(c, t, n, s, beta):
    rh = float(rho(c, t, n, s, beta))
    if 1 - (c + 1) * float(ubar(c, t, n, s, beta)) < 0:
        return -9.0
    mu = (2 * n - 2 * t - s - 1) / (2 * t - s + 1)
    th = 4 / (c - 1) if s == 1 else max(1 / sqrt(c * mu * (s - 1) / (2 * s)), 4 / (s * (c - 1)))
    kap = c * (2 * n - 2 * t - s - 1) / (2 * t - s)
    return rh - ((c + 1) * (1 - rh) * (1 + th) / (kap - 1) + (2 - rh) * th)


if __name__ == "__main__":
    mode, c = sys.argv[1], int(sys.argv[2])
    if mode == "crude":
        T = int(sys.argv[4])
        for t in range(1, T + 1):
            ns = {"4t1": [4 * t + 1], "scan": range(4 * t + 1, 5 * t + 2)}[sys.argv[3]]
            for n in ns:
                v = V(c, t, n)
                w = max((Fr(v * B(c, t, n, s), L(c, t, n, s) ** 2) if L(c, t, n, s) else Fr(10**9), s)
                        for s in range(1, 2 * t + 1))
                neg = [s for s in range(1, 2 * t + 1) if L(c, t, n, s) <= 0]
                if t % 5 == 0 or w[0] > Fr(1, 2) or neg:
                    print(t, n, "max VB/L^2 = %.4f at s=%d" % (float(w[0]), w[1]),
                          "L<=0 at", neg[:3], flush=True)
    elif mode == "lemma3":
        beta, T = Fr(sys.argv[3]), int(sys.argv[4])
        bad = []
        for t in range(1, T + 1):
            n = 4 * t + 1
            for s in range(1, 2 * t + 1):
                a, b = n - 1 - s, s - 1
                Ps = [P(c, a, b, k) for k in range(t + 1)]
                l = Ps[t] + c * Ps[t - 1]
                if min(Ps) <= 0 or l <= 0 or Fr(Ps[t - 1], l) > ubar(c, t, n, s, beta) \
                        or (c + 1) * ubar(c, t, n, s, beta) >= 1:
                    bad.append((t, s))
        print("c=%d beta=%s: Lemma 3 failures (t<=%d):" % (c, beta, T), len(bad), bad[:8])
    elif mode == "step":
        beta, T = Fr(sys.argv[3]), int(sys.argv[4])
        worst, bad = None, []
        for t in range(1, T + 1):
            n = 4 * t + 1
            for s in range(1, 2 * t):
                r = Fr(B(c, t, n, s + 1), B(c, t, n, s)) / rho(c, t, n, s, beta)
                if r > 1:
                    bad.append((t, s, float(r)))
                if worst is None or r > worst[0]:
                    worst = (r, t, s)
        print("c=%d beta=%s: (S) failures:" % (c, beta), len(bad), bad[:6],
              "worst B(s+1)/(rho B(s)) = %.4f at" % float(worst[0]), worst[1:])
    elif mode == "star":
        beta, T = Fr(sys.argv[3]), int(sys.argv[4])
        res = [(star_margin(c, t, 4 * t + 1, s, beta), t, s) for t in range(1, T + 1)
               for s in range(1, 2 * t)]
        bad = [r for r in res if r[0] < 0]
        print("c=%d beta=%s: (*) failures:" % (c, beta), len(bad), "of", len(res),
              sorted(bad)[:5], "worst", min(res))
    elif mode == "limit":
        beta = Fr(sys.argv[3])
        t = 10 ** 6
        for x in [0.01, 0.1, 0.2, 0.5, 0.8, 1.0, 1.2, 1.4, 1.6, 1.8, 1.9, 1.99]:
            s = int(x * t)
            print("x=%.2f  margin %.4f" % (x, star_margin(c, t, 4 * t + 1, s, beta)))


def Ncoeffs(c, n, s, upto):
    """N(x) = [w^x] (1 + c w^2)^m (2 + (c-1) w)^s, m = n - s - 1, x <= upto."""
    m = n - s - 1
    N = [0] * (upto + 1)
    for j in range(m + 1):
        if 2 * j > upto:
            break
        for r in range(s + 1):
            x = 2 * j + r
            if x > upto:
                break
            N[x] += c ** j * comb(m, j) * comb(s, r) * (c - 1) ** r * 2 ** (s - r)
    return N


def frac_theta(c, n, t, s):
    """The fractional-split pairing constant: max target load, exact (sec. 8, item 2)."""
    m, M = n - s - 1, 2 * t - s
    a = lambda j: c ** j * comb(m, j) if 0 <= j <= m else 0
    bt = lambda r: comb(s, r) * (c - 1) ** r * 2 ** (s - r) if 0 <= r <= s else 0
    load = {}
    for r in range(s + 1):
        if M - 1 - r < 0 or (M - 1 - r) % 2:
            continue
        j = (M - 1 - r) // 2
        R1 = Fr(bt(r + 1), bt(r)) if r + 1 <= s else Fr(0)
        R2 = Fr(bt(r - 1) * a(j + 1), bt(r) * a(j)) if r >= 1 and a(j + 1) else Fr(0)
        for key in ([r + 1] if R1 else []) + ([r - 1] if R2 else []):
            load[key] = load.get(key, 0) + 1 / (R1 + R2)
    return max(load.values())


def diagnose(c, t, beta):
    n = 4 * t + 1
    rows = []
    for s in range(1, 2 * t):
        M = 2 * t - s
        N = Ncoeffs(c, n, s, M)
        F2 = sum(N[:M - 1])
        th_exact = Fr(N[M - 1], N[M])
        tau_exact = Fr(F2, N[M] + N[M - 1])
        kap = Fr(c * (2 * n - 2 * t - s - 1), 2 * t - s)
        rh = rho(c, t, n, s, beta)
        mu = (2 * n - 2 * t - s - 1) / (2 * t - s + 1)
        th_cf = 4 / (c - 1) if s == 1 else max(1 / sqrt(c * mu * (s - 1) / (2 * s)),
                                               4 / (s * (c - 1)))
        th_fr = frac_theta(c, n, t, s)
        rhs = lambda th, tau: (c + 1) * (1 - rh) * (1 + th) * tau + (2 - rh) * th
        rows.append((s, float(rh), float(th_exact), float(th_fr), th_cf, float(tau_exact),
                     float(1 / (kap - 1)),
                     float(rh - rhs(th_fr, 1 / (kap - 1))), float(rh - rhs(th_exact, tau_exact))))
    return rows


if __name__ == "__main__" and sys.argv[1] == "diag":
    c, t, beta = int(sys.argv[2]), int(sys.argv[3]), Fr(sys.argv[4])
    print("s rho theta_exact theta_frac theta_cf tau_exact 1/(k-1) margin(frac,kappa) margin(exact)")
    rows = diagnose(c, t, beta)
    step = max(1, len(rows) // 25)
    for r in rows[::step] + [min(rows, key=lambda r: r[7])]:
        print("%3d %.4f %.4f %.4f %.4f %.4f %.4f %+.4f %+.4f" % r)
