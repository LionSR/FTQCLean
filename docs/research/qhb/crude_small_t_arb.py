"""Certified (python-flint arb) per-t checks that lower the threshold of Section 7.

At n0 = 6t - 1:
  (a) for 4 <= t <= 12: E(s) < 1 for every 4 <= s <= 2t (E as in Section 5, exact formula);
  (b) for 13 <= t <= 59: E(4) < 1, E(5) < 1, and Phi(t, s) < 0 for every 4 <= s <= 2t - 2
      (Phi as in Step 3, before the 7.367/t relaxation).
Together with Section 7 (t >= 60) and Step 1, this gives (*) for every t >= 4 without the
polynomial checks of Section 6.  Usage: python3 crude_small_t_arb.py
"""
from flint import arb, fmpq, ctx

ctx.prec = 200


def q(p, r=1):
    return arb(fmpq(p, r))


def E(t, s):
    n = 6 * t - 1
    tt, nn, ss = q(t), q(n), q(s)
    rho0 = 3 * (nn - tt + 1) / tt
    R = 3 * (nn - ss - tt + 1)
    rho = R / tt
    qt = (tt - ss / 2 + 1) / R
    f = nn / (nn - tt) * rho0 / (rho0 - 1) * rho / (rho - 1) * q(2) ** s
    for i in range(s - 1):
        f *= 1 - tt / (nn - 1 - i)
    F = (tt + 1).gamma() / ((tt - ss / 2 + 1).gamma() * R ** (ss / 2))
    f *= F * (1 + qt.sqrt()) ** s
    for sg in range(1, s):
        f /= (1 - 4 * tt / (3 * nn - 5 * sg + 2)) ** 2
    return f


def Phi(t, s):
    n = 6 * t - 1
    tt, nn, ss = q(t), q(n), q(s)
    Rp = 3 * (nn - ss - tt - 1)
    return (2 * (1 - tt / (nn - ss)).log() + 1 / (12 * tt) + 2 * q(2).log()
            + ((tt - ss / 2) / Rp).log() + 3 * ss / Rp
            + 2 * (1 + ((tt - ss / 2) / Rp).sqrt()).log()
            - 4 * (1 - 4 * tt / (3 * nn - 5 * ss - 3)).log())


if __name__ == "__main__":
    ok_a = all(E(t, s) < 1 for t in range(4, 13) for s in range(4, 2 * t + 1))
    print("certified (a) E(s) < 1, 4 <= t <= 12, 4 <= s <= 2t:", ok_a)
    ok_b = all(E(t, 4) < 1 and E(t, 5) < 1 for t in range(13, 60))
    ok_c = all(Phi(t, s) < 0 for t in range(13, 60) for s in range(4, 2 * t - 1))
    print("certified (b) E(4), E(5) < 1, 13 <= t <= 59:", ok_b)
    print("certified (b) Phi(t, s) < 0, 13 <= t <= 59, 4 <= s <= 2t - 2:", ok_c)
    worst = max(Phi(t, s).upper() for t in range(13, 60) for s in range(4, 2 * t - 1))
    print("largest upper bound of Phi there:", worst.str(6, radius=False))
    worstE = max(E(t, s).upper() for t in range(4, 13) for s in range(4, 2 * t + 1))
    print("largest upper bound of E in (a):", worstE.str(6, radius=False))
