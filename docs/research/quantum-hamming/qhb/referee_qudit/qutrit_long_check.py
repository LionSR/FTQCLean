"""Exact checks for QutritLong.lean (c = 8): the crude inequality V B(s) <= L(s)^2 at
n0(t) = ceil((373t+84)/84) and n0 + 1, n0 + 7, 2 n0 for t <= 30 and all 1 <= s <= 2t; the base
V B(1) <= (3/5) L(1)^2; and B(2) <= (5/3) fac(1)^2 B(1) (the first step).  Also the point
where the crude ratio is largest."""
import sys
sys.path.insert(0, '.')
from fractions import Fraction as Fr
import importlib.util
spec = importlib.util.spec_from_file_location("truth", "truth.py")
src = open("truth.py").read().split("# ---")[0]
ns = {}
exec(compile(src.split("\nfor ")[0] if "\nfor " in src else src, "truth", "exec"), ns)
L, V, B = ns['L'], ns['V'], ns['B']
c = 8
def n0(t): return (373 * t + 167) // 84
worst = (0, None); worst1 = (0, None); worst_step1 = (0, None)
for t in range(1, 31):
    for n in sorted({n0(t), n0(t) + 1, n0(t) + 7, 2 * n0(t)}):
        v = V(c, n, t)
        for s in range(1, 2 * t + 1):
            l = L(c, n, t, s); b = B(c, n, t, s)
            assert l > 0
            r = Fr(v * b, l * l)
            assert r <= 1, (t, n, s)
            if r > worst[0]: worst = (r, (t, n, s))
        r1 = Fr(v * B(c, n, t, 1), L(c, n, t, 1) ** 2)
        if r1 > worst1[0]: worst1 = (r1, (t, n))
        assert r1 <= Fr(3, 5)
        fac1 = 1 - Fr(18 * t, 16 * n - 22 + 6)
        st = Fr(B(c, n, t, 2), B(c, n, t, 1)) / (fac1 ** 2) if t >= 1 and 2 <= 2 * t else 0
        if st > worst_step1[0]: worst_step1 = (st, (t, n))
        assert st <= Fr(5, 3), (t, n, st)
print("crude ratio max", float(worst[0]), "at", worst[1])
print("V B(1)/L(1)^2 max", float(worst1[0]), "at", worst1[1], "(bound 3/5)")
print("B(2)/(fac(1)^2 B(1)) max", float(worst_step1[0]), "at", worst_step1[1], "(bound 5/3)")
