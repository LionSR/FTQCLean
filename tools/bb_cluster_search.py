#!/usr/bin/env python3
"""Generate the tables of the distance searches of the bivariate bicycle codes.

    tools/bb_cluster_search.py [--check] BB90 BB108 BB144

For each code this rewrites the tables of `FTQCLean/Stabilizer/<code>/Data.lean` (everything after
`qubitEquiv`), the chunks `FTQCLean/Stabilizer/<code>/Search<i>.lean` and the theorem
`grow_frontier` of `FTQCLean/Stabilizer/GroupAlgebra/BivariateBicycle<n>.lean`. The search is
`ClusterSearch.grow`, simulated here node for node; with `--check` it only runs the search, and
also checks that it fails when asked for a distance one larger.

The tables are data: the kernel checks every one of them, so a wrong table fails to build and
cannot prove anything false. The numbering of the qubits is read from `diagOrder` in `Data.lean`.
"""
import re
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / 'FTQCLean' / 'Stabilizer'
# name: (l, m, A, B, number of logical qubits, distance, depth of `frontier`)
CODES = {
    'BB90': (15, 3, [(9, 0), (0, 1), (0, 2)], [(0, 0), (2, 0), (7, 0)], 8, 10, 2),
    'BB108': (9, 6, [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)], 8, 10, 2),
    'BB144': (12, 6, [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)], 12, 12, 3),
}
W_FLIP = 3        # each qubit flips at most three `Z`-checks
THEOREM_NODES = 5000   # nodes of the search per theorem: the kernel checks small parts faster
FILE_NODES = 60000     # nodes of the search per file
sys.setrecursionlimit(100000)


def popcount(x):
    return bin(x).count('1')


def reduce_basis(rows):
    """Reduced echelon form, as a dict from the leading bit to the row."""
    piv = {}
    for r in rows:
        for p, v in piv.items():
            if r >> p & 1:
                r ^= v
        if r:
            p = r.bit_length() - 1
            for q in list(piv):
                if piv[q] >> p & 1:
                    piv[q] ^= r
            piv[p] = r
    return piv


def kernel(rows, n):
    piv = reduce_basis(rows)
    out = []
    for f in (j for j in range(n) if j not in piv):
        v = 1 << f
        for p, r in piv.items():
            if r >> f & 1:
                v |= 1 << p
        out.append(v)
    return out


def complement(sub, vectors):
    """Vectors of `vectors` independent modulo the span of `sub`."""
    piv = reduce_basis(sub)
    out = []
    for v in vectors:
        w = v
        for p in sorted(piv, reverse=True):
            if w >> p & 1:
                w ^= piv[p]
        if w:
            out.append(v)
            piv = reduce_basis(list(piv.values()) + [v])
    return out


def build(name):
    l, m, A, B, k, d, depth = CODES[name]
    N = l * m
    n = 2 * N
    data = (ROOT / name / 'Data.lean').read_text()
    body = re.search(r'def diagOrder[^!]*!\[([^\]]*)\]', data).group(1)
    order = [int(x) for x in body.replace('\n', ' ').split(',')]
    Gs = [(x // m, x % m) for x in order]
    pos = {g: t for t, g in enumerate(Gs)}

    def q(blk, g):
        return 2 * pos[(g[0] % l, g[1] % m)] + blk

    HZ, HX = [], []
    for g in Gs:
        HZ.append(sum(1 << q(0, (g[0] + a, g[1] + b)) for a, b in B) |
                  sum(1 << q(1, (g[0] + a, g[1] + b)) for a, b in A))
        HX.append(sum(1 << q(0, (g[0] - a, g[1] - b)) for a, b in A) |
                  sum(1 << q(1, (g[0] - a, g[1] - b)) for a, b in B))
    assert all(popcount(x & z) % 2 == 0 for x in HX for z in HZ)
    xs = complement(HX, kernel(HZ, n))
    zs0 = complement(HZ, kernel(HX, n))
    assert len(xs) == len(zs0) == k
    M = [[popcount(x & z) & 1 for z in zs0] + [int(i == j) for j in range(k)]
         for i, x in enumerate(xs)]
    for c in range(k):
        r = next(r for r in range(c, k) if M[r][c])
        M[c], M[r] = M[r], M[c]
        for r in range(k):
            if r != c and M[r][c]:
                M[r] = [a ^ b for a, b in zip(M[r], M[c])]
    inv = [row[k:] for row in M]
    zs = []
    for j in range(k):
        v = 0
        for t in range(k):
            if inv[t][j]:
                v ^= zs0[t]
        zs.append(v)
    assert all((popcount(x & z) & 1) == int(i == j)
               for i, x in enumerate(xs) for j, z in enumerate(zs))
    # the `Z`-check of `Gs[t]` is row `N - 1 - t` (`checkEquiv`), the logical operators follow
    col = []
    for qq in range(n):
        c = sum(1 << (N - 1 - t) for t, r in enumerate(HZ) if r >> qq & 1)
        c |= sum(1 << (N + j) for j, z in enumerate(zs) if z >> qq & 1)
        col.append(c)
    nbr = [[qq for qq in range(n) if col[qq] >> c & 1] for c in range(N)]
    assert all(len(L) == 6 for L in nbr)
    rows = [0] * N                                      # `X`-checks by `gridEquiv`
    for t, g in enumerate(Gs):
        rows[g[0] * m + g[1]] = HX[t]
    return dict(name=name, l=l, m=m, n=n, N=N, k=k, d=d, depth=depth, col=col, nbr=nbr,
                F=(1 << N) - 1, xs=xs, zs=zs, rows=rows, data=data)


def grow(D, k, s, E, cnt):
    """`ClusterSearch.grow`, counting the nodes."""
    col, nbr, F = D['col'], D['nbr'], D['F']
    cnt[0] += 1
    t = s & F
    if t == 0:
        return s == 0
    if popcount(t) > W_FLIP * k or k == 0:
        return True
    for q in nbr[t.bit_length() - 1]:
        if not E >> q & 1:
            if not grow(D, k - 1, s ^ col[q], E | 1 << q, cnt):
                return False
        E |= 1 << q
    return True


def expand_branch(D, h, L, E):
    """`ClusterSearch.expandBranch`."""
    out = []
    for q in L:
        if not E >> q & 1:
            out += h(D['col'][q], E | 1 << q)
        E |= 1 << q
    return out


def expand(D, depth, k, s, E):
    """`ClusterSearch.expand`."""
    if depth == 0 or k == 0:
        return [(k, s, E)]
    t = s & D['F']
    if t == 0 or popcount(t) > W_FLIP * k:
        return [(k, s, E)]
    return expand_branch(D, lambda c, E2: expand(D, depth - 1, k - 1, s ^ c, E2),
                         D['nbr'][t.bit_length() - 1], E)


def plan(D):
    """The open nodes of `frontier` with their sizes, cut into theorems and files."""
    K = D['d'] - 2
    fr = expand_branch(D, lambda c, E: expand(D, D['depth'], K, c, E), [0, 1], 0)
    sizes = []
    for k, s, E in fr:
        cnt = [0]
        assert grow(D, k, s, E, cnt), f"{D['name']}: the search fails"
        sizes.append(cnt[0])
    bounds, acc = [], 0
    for i, z in enumerate(sizes):
        if acc and acc + z > THEOREM_NODES:
            bounds.append(i)
            acc = 0
        acc += z
    bounds.append(len(sizes))
    files, cur, acc, a = [], [], 0, 0
    for b in bounds:
        z = sum(sizes[a:b])
        if cur and acc + z > FILE_NODES:
            files.append(cur)
            cur, acc = [], 0
        cur.append((a, b, z))
        acc += z
        a = b
    files.append(cur)
    return sizes, bounds, files


def check(D):
    sizes, _, _ = plan(D)
    K = D['d'] - 1
    E, ok = 0, True
    for q in (0, 1):                                   # a distance one larger must fail
        ok = ok and grow(D, K, D['col'][q], E | 1 << q, [0])
        E |= 1 << q
    print(f"{D['name']}: the search visits {sum(sizes)} nodes; "
          f"distance {D['d'] + 1}: {'passes (wrong!)' if ok else 'fails, as it should'}")


def nat_list(xs):
    return textwrap.fill(', '.join(map(str, xs)) + ']', 100, initial_indent='  ![',
                         subsequent_indent='    ')


def big_nat(x):
    digits = []
    while x:
        digits.append(x & ((1 << 256) - 1))
        x >>= 256
    toks = ['0x%064x' % v for v in reversed(digits or [0])]
    return '  ClusterSearch.ofDigits256\n    [' + ',\n     '.join(toks) + ']'


def write_data(D, bounds):
    name, l, m, n, N, k = D['name'], D['l'], D['m'], D['n'], D['N'], D['k']
    W = N + k
    G = f'ZMod {l} × ZMod {m}'
    colT = sum(c << (W * q) for q, c in enumerate(D['col']))
    nbT = sum(q << (8 * (6 * c + t)) for c, L in enumerate(D['nbr']) for t, q in enumerate(L))
    rowT = sum(r << (n * i) for i, r in enumerate(D['rows']))
    shifts = ', '.join(['x % 256'] + [f'(x >>> {8 * t}) % 256' for t in range(1, 6)])
    data = D['data']
    head = data[:data.index('/-- The `Z`-checks in the opposite order of the search. -/')]
    tables = f'''/-- The `Z`-checks in the opposite order of the search. -/
def checkEquiv : Fin {N} ≃ {G} :=
  Fin.revPerm.trans (diagPerm.symm.trans (gridEquiv {l} {m}).symm)

/-- `{k}` `Z`-logical operators, as bit masks of the qubits. -/
def zMask : Fin {k} → ℕ :=
{nat_list(D['zs'])}

/-- The matrix of the search: the `Z`-checks, then the `Z`-logical operators. -/
def matrix : Matrix (Fin ({N} + {k})) (Fin {n}) F2 :=
  Matrix.of fun r q => Fin.addCases (fun j => bbHZ {l} {m} A B (checkEquiv j) (qubitEquiv.symm q))
    (fun j => if (zMask j).testBit q then 1 else 0) r

theorem matrix_castAdd (j : Fin {N}) (q : Fin {n}) :
    matrix (Fin.castAdd {k} j) q = bbHZ {l} {m} A B (checkEquiv j) (qubitEquiv.symm q) := by
  simp [matrix]

/-- The codes of the qubits, `{W}` bits each. -/
def colTable : ℕ :=
{big_nat(colT)}

/-- The code of a qubit. -/
def col (q : ℕ) : ℕ := (colTable >>> ({W} * q)) % 2 ^ {W}

theorem matrixCode_single (i : Fin {n}) :
    ClusterSearch.matrixCode matrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The six qubits of each `Z`-check, a byte each. -/
def nbrTable : ℕ :=
{big_nat(nbT)}

/-- The qubits of a `Z`-check. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (48 * c)
  [{shifts}]

theorem nbr_spec : ∀ (i : Fin {n}) (c : Fin {N}), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin {n}, SyndromeSearch.pop {N} (col i &&& (2 ^ {N} - 1)) ≤ 3 := by
  decide +kernel

/-- The `X`-checks, `{n}` bits each, by the numbering `gridEquiv`. -/
def rowTable : ℕ :=
{big_nat(rowT)}

/-- The `X`-check of a group element, as a bit mask of the qubits. -/
def rowMask (g : {G}) : ℕ := (rowTable >>> ({n} * (gridEquiv {l} {m} g).val)) % 2 ^ {n}

theorem rowMask_spec : ∀ (g : {G}) (q : Fin {n}),
    bbHX {l} {m} A B g (qubitEquiv.symm q) = if (rowMask g).testBit q then 1 else 0 := by
  decide +kernel

theorem maskCode_rowMask : ∀ g : {G},
    ClusterSearch.maskCode col {n} (rowMask g) >>> {N} = 0 := by
  decide +kernel

/-- `{k}` `X`-logical operators, as bit masks of the qubits. -/
def xMask : Fin {k} → ℕ :=
{nat_list(D['xs'])}

theorem maskCode_xMask_syndrome : ∀ i : Fin {k},
    ClusterSearch.maskCode col {n} (xMask i) &&& (2 ^ {N} - 1) = 0 := by
  decide +kernel

theorem maskCode_xMask_logical : ∀ i j : Fin {k},
    (ClusterSearch.maskCode col {n} (xMask i)).testBit ({N} + j) = decide (i = j) := by
  decide +kernel

/-- The open nodes of the search {D['depth']} levels below the two qubits of the origin. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ {N} - 1) 3 {D['depth']} {D['d'] - 2})
    col [0, 1] 0

theorem frontier_drop : frontier.drop {bounds[-1]} = [] := by
  decide +kernel

end {name}
'''
    (ROOT / name / 'Data.lean').write_text(head + tables)


def write_chunks(D, files, title):
    name, N = D['name'], D['N']
    for old in (ROOT / name).glob('Search*.lean'):
        old.unlink()
    t = 0
    for i, grp in enumerate(files):
        thms = []
        for a, b, z in grp:
            thms.append(f'''/-- The open nodes `{a}` to `{b - 1}` ({z} nodes). -/
theorem search{t} : ∀ x ∈ (frontier.drop {a}).take ({b} - {a}),
    ClusterSearch.grow col nbr (2 ^ {N} - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel
''')
            t += 1
        nodes = sum(z for _, _, z in grp)
        (ROOT / name / f'Search{i}.lean').write_text(f'''/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.{name}.Data

/-!
# The search for the `{title}` bivariate bicycle code: chunk {i}

The open nodes `{grp[0][0]}` to `{grp[-1][1] - 1}` of `{name}.frontier` ({nodes} nodes of the search),
in parts of a few thousand nodes: the kernel checks a small part faster.
-/

namespace {name}

{chr(10).join(thms)}
end {name}
''')


def write_main(D, bounds, files):
    name, N = D['name'], D['N']
    path = ROOT / f'BivariateBicycle{name[2:]}.lean'
    s = path.read_text()
    s = re.sub(rf'(import FTQCLean\.Stabilizer\.{name}\.Search\d+\n)+',
               ''.join(f'import FTQCLean.Stabilizer.{name}.Search{i}\n'
                       for i in range(len(files))), s)
    F = f'2 ^ {N} - 1'
    bs = textwrap.fill('(bs := [' + ', '.join(map(str, bounds)) + '])', 100,
                       initial_indent='    ', subsequent_indent='      ')
    ch = textwrap.fill('⟨' + ', '.join([f'search{j}' for j in range(len(bounds))] +
                                       ['frontier_drop']) + '⟩', 100,
                       initial_indent='    ', subsequent_indent='      ')
    new = f'''theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr ({F}) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr ({F}) 3 x.1 x.2.1 x.2.2 = true)
{bs}
{ch}
'''
    a = s.index('theorem grow_frontier')
    b = s.index('\n\n', a) + 1
    path.write_text(s[:a] + new + s[b:])


def main(argv):
    only_check = '--check' in argv
    for name in (a for a in argv if a != '--check'):
        D = build(name)
        if only_check:
            check(D)
            continue
        sizes, bounds, files = plan(D)
        title = re.search(r'search for the `(\[\[[0-9, ]*\]\])`', D['data']).group(1)
        write_data(D, bounds)
        write_chunks(D, files, title)
        write_main(D, bounds, files)
        print(f'{name}: {sum(sizes)} nodes, {len(bounds)} theorems in {len(files)} files')


if __name__ == '__main__':
    main(sys.argv[1:])
