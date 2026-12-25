#!/usr/bin/env python3
"""Dual-basis data of Q_4 for the Lean proof of the encoder checks (`Hamming.Q15`): vectors
h_i (H h_i = e_i, L h_i = 0) and functionals phi_k (phi_k . row_l = delta, phi_k . L_a = 0,
phi_k . h_i = 0), so that 1 = H^T Phi + Hh H + L^T L over F_2.  Prints the masks."""
import itertools
from design import N, R, K, LG, ROWS, dot

def solve(cons, n=N):
    """A word w with dot(c, w) == b for all (c, b) in cons (brute force)."""
    for w in range(1 << n):
        if all(dot(c, w) == b for c, b in cons):
            return w
    raise ValueError

HH = [solve([(ROWS[l], int(l == i)) for l in range(R)] + [(L, 0) for L in LG]) for i in range(R)]
PHI = [solve([(ROWS[l], int(l == k)) for l in range(R)] + [(L, 0) for L in LG] +
             [(h, 0) for h in HH]) for k in range(R)]
for j in range(N):
    for m in range(N):
        v = sum((PHI[k] >> m & 1) * (ROWS[k] >> j & 1) for k in range(R)) + \
            sum((ROWS[i] >> m & 1) * (HH[i] >> j & 1) for i in range(R)) + \
            sum((L >> m & 1) * (L >> j & 1) for L in LG)
        assert v % 2 == int(j == m)
print("ROWS", ROWS)
print("LG", LG)
print("HH", HH)
print("PHI", PHI)
