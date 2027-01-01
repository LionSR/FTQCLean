"""Symbolic checks of the two Z = 0 identities used in the Lean proof (FTQCLean/Quantum/Code/Rains/Kernel.lean).

Bound family (eps = +1) and shadow family (eps = -1); k1 = 10 - 11t, k2 = 2 - t; W = (2+X)^{-2t}.
Checks R(X) w = 4 [k1 X(1+X) W + eps k2 X W + 2((2t+1)(1+X)(1+X+eps)W - (X(1+X)(1+X+eps)W)')]
with w = (2+X)^{-2t-1}, as rational functions in X with symbolic t (hR_plus, hR_minus).
"""
import sympy as sp

X, t, y = sp.symbols('X t y')   # y stands for (2+X)^(-2t-1)
W = (2 + X) * y                     # (2+X)^(-2t)
dW = -2 * t * y                     # derivative of (2+X)^(-2t)
Rp = 64 * t + (64 * t + 48) * X + (72 - 8 * t) * X ** 2 + (24 - 12 * t) * X ** 3
Rm = (48 - 48 * t) * X + (72 - 64 * t) * X ** 2 + (24 - 12 * t) * X ** 3
for eps, R in ((1, Rp), (-1, Rm)):
    k1, k2 = 10 - 11 * t, 2 - t
    P = X * (1 + X) * (1 + X + eps)
    dG = sp.diff(P, X) * W + P * dW
    rhs = 4 * (k1 * X * (1 + X) * W + eps * k2 * X * W
               + 2 * ((2 * t + 1) * (1 + X) * (1 + X + eps) * W - dG))
    print(eps, sp.expand(R * y - rhs))
