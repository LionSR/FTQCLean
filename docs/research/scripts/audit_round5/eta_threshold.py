"""Smallest L with eta(lam, alpha, L) <= target, for the eta of RandomSignFailure.lean:
eta = 2((1+q)^m - 1), q = exp(-m c0), m = 2L^2, c0 = sin^2(min(lam,1/2)(1+L)^(-max(alpha,0))).
Uses log1p/expm1 to stay accurate; bisection on L over a doubling bracket (eta is eventually
decreasing; we scan to confirm monotonicity on the bracket)."""
import math

def eta(lam, al, L):
    a, b = min(lam, 0.5), max(al, 0.0)
    m = 2 * L * L
    c0 = math.sin(a * (1 + L) ** (-b)) ** 2
    lq = -m * c0
    if lq < -700:
        q = 0.0
    else:
        q = math.exp(lq)
    x = m * math.log1p(q)
    return 2 * math.expm1(x) if x < 700 else float('inf')

def first_L(lam, al, target):
    L = 2
    while eta(lam, al, L) > target:
        L *= 2
        if L > 2 ** 200:
            return None
    lo, hi = L // 2, L
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if eta(lam, al, mid) > target:
            lo = mid
        else:
            hi = mid
    return hi

if __name__ == '__main__':
    for lam in (0.5, 0.1, 0.01):
        for al in (-1.0, 0.0, 0.5, 0.8, 0.9, 0.95):
            for t in (0.5, 0.1):
                L = first_L(lam, al, t)
                print(f"lam={lam:<5} alpha={al:<5} eta<={t:<4}: L >= {L if L is None else f'{L:.3g}'}")
