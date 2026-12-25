"""Checks for referee_sparse_ec_window.md.

1. Shor [[9,1,3]]: the X-type checks (which detect Z errors) number r = 2, and the degenerate
   Z errors on one block of three share a syndrome; 2^r = 4 < n + 1 = 10. So "2^r >= n + 1 for
   every distance-3 CSS code" (Lemma C's corollary in the note) fails, and the per-qubit
   indicator is an AND of 2 bits (Toffoli depth 1 with fan-in 3).
2. Steane [[7,1,3]] (Hamming [7,4] for X errors): for every qubit i and every set S of two other
   positions there is a codeword c of the Hamming code with c_i = 1 and c_S = 0. Hence the
   decision "correct qubit i" (invariant under adding codewords) depends on at least 3 positions
   other than i, so it needs at least 2 sequential layers of fan-in-3 gates.
"""
import itertools

def span(rows, n):
    out = set()
    for coeffs in itertools.product([0, 1], repeat=len(rows)):
        v = [0] * n
        for c, r in zip(coeffs, rows):
            if c:
                v = [a ^ b for a, b in zip(v, r)]
        out.add(tuple(v))
    return out

# Shor code: Z errors are detected by the X-type checks X1..X6, X4..X9.
n = 9
xchecks = [[1]*6 + [0]*3, [0]*3 + [1]*6]
syn = lambda e: tuple(sum(a*b for a, b in zip(h, e)) % 2 for h in xchecks)
singles = {i: syn([int(j == i) for j in range(n)]) for i in range(n)}
print("Shor: r =", len(xchecks), " distinct single-Z syndromes:", sorted(set(singles.values())))
# every single Z error is corrected by a representative in its block (degenerate):
print("Shor: blocks share syndromes:", [singles[0], singles[3], singles[6]])

# Steane / Hamming [7,4]: parity checks
H = [[1,0,1,0,1,0,1],[0,1,1,0,0,1,1],[0,0,0,1,1,1,1]]
code = [c for c in itertools.product([0,1], repeat=7)
        if all(sum(a*b for a, b in zip(h, c)) % 2 == 0 for h in H)]
ok = True
for i in range(7):
    for S in itertools.combinations([j for j in range(7) if j != i], 2):
        if not any(c[i] == 1 and all(c[s] == 0 for s in S) for c in code):
            ok = False
            print("fails at", i, S)
print("Steane: every (i, S, |S|=2) has a codeword with c_i=1, c_S=0:", ok)
