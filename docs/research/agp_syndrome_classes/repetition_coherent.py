"""Repetition code, independent coherent rotations exp(-i th X) on every qubit, ideal syndrome
extraction (records kept), majority correction.  Exact logical failure probability by summing
over syndrome classes (each class = {E, complement of E}), compared with the stochastic value
for p = sin^2 th.  Memory over T rounds: the per-class logical operator is a product of
a_s I + b_s X_L, so the flip amplitudes accumulate coherently."""
import numpy as np
from itertools import product
from math import comb

def one_round(n, th):
    """Per-syndrome logical Kraus operators K_s = a_s I + b_s X_L (after majority correction)."""
    c, s = np.cos(th), -1j * np.sin(th)
    ops = []
    for E in product([0, 1], repeat=n):
        w = sum(E)
        if w > n // 2: continue                     # E = the minimum-weight member of its class
        a = c ** (n - w) * s ** w                   # amplitude of E (corrected: identity)
        b = c ** w * s ** (n - w)                   # amplitude of the complement (logical X)
        ops.append((a, b))
    return ops

def fail_one(n, th):
    return sum(abs(b) ** 2 for a, b in one_round(n, th))

def stoch(n, p):
    return sum(comb(n, k) * p ** k * (1 - p) ** (n - k) for k in range(n // 2 + 1, n + 1))

for n in [3, 5, 7]:
    for th in [0.1, 0.3, 0.6]:
        p = np.sin(th) ** 2
        print(f"n={n} th={th}: coherent fail {fail_one(n, th):.6e}  stochastic(p=sin^2) "
              f"{stoch(n, p):.6e}")

def memory(n, th, T):
    """Exact failure probability after T rounds, logical |0> input; the history of syndromes is
    recorded, so different histories do not interfere."""
    ops = one_round(n, th)
    # state over histories: track for each history the logical 2-vector; sum |.|^2 at the end
    # all classes share the same structure, so propagate a distribution over (amplitude vectors)
    vecs = [np.array([1.0 + 0j, 0j])]
    for _ in range(T):
        new = []
        for v in vecs:
            for a, b in ops:
                new.append(np.array([a * v[0] + b * v[1], b * v[0] + a * v[1]]))
        vecs = new
    return sum(abs(v[1]) ** 2 for v in vecs)

n, th = 3, 0.15
p = np.sin(th) ** 2; q = stoch(n, p)
print(f"\nmemory n={n} th={th}: per-round stochastic q = {q:.4e}")
for T in [1, 2, 4, 6, 8]:
    m = memory(n, th, T)
    sto = (1 - (1 - 2 * q) ** T) / 2
    print(f"T={T}: coherent fail {m:.4e}   stochastic fail {sto:.4e}   ratio {m/sto:.2f}")
