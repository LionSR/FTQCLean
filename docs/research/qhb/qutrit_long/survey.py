"""Float survey of the long-range qutrit certificate (c = 8, n >= n0(t) = ceil(1 + 373t/84)).

Models the Lean checks of Cert4.lean transposed to c = 8:
  rho = fac6^2, fac6 = 1 - 18t/(16n - 22s + 6)  (Lemma 3 with beta = 3);
  at s = 1: rho1 = min(1, fac6^2/gamma)  (gamma-chain: V B(1) <= gamma L(1)^2);
  loads l(r) = 1/Rlb, Rlb = 7(s-r)/(2(r+1)) + 16 mu r/(7(s-r+1)); theta = max neighbour sum;
  (*): 9(1-rho)(1+theta)/(8A-1) + (2-rho)theta <= rho,  A = (2n-2t-s-1)/(2t-s).
Region I: t <= T exact at n = n0(t), mu = (2n-2t-s-1)/(2t-s+1).
Region II: t > T, I intervals of x = s/t, exact loads for s < S with uniform mu, 25 cells of r/s
for s >= S.   Usage: python3 survey.py T I S gamma
"""
import sys
from math import comb

NU = 373 / 84


def n0(t):
    return -(-(373 * t + 84) // 84)


def fac6(t, n, s):
    return 1 - 18 * t / (16 * n - 22 * s + 6)


def Rlb(mu, s, r):
    return 7 * (s - r) / (2 * (r + 1)) + 16 * mu * r / (7 * (s - r + 1))


def theta(mu, s):
    ell = lambda r: 1 / Rlb(mu, s, r) if 0 <= r < s else 0.0
    return max((ell(k - 1) if k > 0 else 0) + ell(k + 1) for k in range(s + 2))


def star(rho, A, th):
    return rho - (9 * (1 - rho) * (1 + th) / (8 * A - 1) + (2 - rho) * th)


def regionI(T, gamma):
    worst = (9, 0, 0)
    w1 = (9, 0)
    for t in range(1, T + 1):
        n = n0(t)
        for s in range(1, 2 * t):
            f = fac6(t, n, s)
            rho = min(1, f * f / gamma) if s == 1 else f * f
            mu = (2 * n - 2 * t - s - 1) / (2 * t - s + 1)
            A = (2 * n - 2 * t - s - 1) / (2 * t - s)
            m = star(rho, A, theta(mu, s))
            if s == 1:
                w1 = min(w1, (m, t))
            else:
                worst = min(worst, (m, t, s))
    return worst, w1


def regionII(T, I, S, gamma, K=25):
    K2 = 2 * NU - 2
    worst = (9, 0)
    for i in range(I):
        x0, x1 = 2 * i / I, 2 * (i + 1) / I
        D = 16 * NU - 22 * x1
        if D <= 0:
            return (-9, i)
        fI = 1 - 18 / D
        AI = (K2 - x0) / (2 - x0)
        muI = (K2 - x0 + 1 / T) / (2 - x0 + 1 / T)
        lo = max(2, int(x0 * T) + 1)
        th = 0
        for s in range(lo, S):
            if s > x1 * 10 ** 9:
                break
            th = max(th, theta(muI, s))
        if x1 * 10 ** 9 >= S:  # cells
            lam = 0
            for k in range(K):
                ya, yb = k / K, (k + 1) / K
                den = 2 - x0 * (1 + ya) + 1 / T
                muC = (K2 - x1 * (1 - ya)) / den if den > 0 else 1000
                mu = max(muI, muC)
                R = 3.5 * (1 - yb) / (yb + 1 / S) + 16 / 7 * mu * ya / (1 - ya + 1 / S)
                lam = max(lam, 1 / R)
            th = max(th, 2 * lam)
        m = star(fI * fI, AI, th)
        worst = min(worst, (m, i))
    # s = 1 for t > T: x in (0, 1/T]
    f1 = 1 - 18 / (16 * NU - 22 / T)
    rho1 = min(1, f1 * f1 / gamma)
    A1 = (K2 - 0) / 2
    mu1 = K2 / 2  # (2n-2t-2)/(2t) >= K2 t/(2t)
    m1 = star(rho1, A1, theta(mu1, 1))
    return worst, m1


def E1(t, n):
    c = 8
    V = sum(c ** i * comb(n, i) for i in range(t + 1))
    B1 = (c + 1) * sum(c ** j * comb(n - 1, j) for j in range(t))
    L1 = c ** t * comb(n - 1, t)
    return V * B1 / L1 ** 2


if __name__ == "__main__":
    T, I, S, gamma = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    (m, t, s), (m1, t1) = regionI(T, gamma)
    print("Region I (t<=%d): worst (*) margin s>=2: %.4f at t=%d s=%d; s=1: %.4f at t=%d" % (T, m, t, s, m1, t1))
    (m, i), mII1 = regionII(T, I, S, gamma)
    print("Region II (I=%d, S=%d): worst margin %.4f at interval %d (x0=%.3f); s=1: %.4f" % (I, S, m, i, 2 * i / I, mII1))
    cb = (24 / 23) ** 2 * (9 / 8) * NU / (NU - 1) ** 2
    print("E(1) closed-form bound as t->inf: %.4f; exact E(1) at n0:" % cb,
          ["%d:%.3f" % (t, E1(t, n0(t))) for t in (1, 2, 5, 10, 30)])
