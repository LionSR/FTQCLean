#!/usr/bin/env python3
"""Generate the distance searches of the triangular color codes.

    tools/color_cluster_search.py [--check] Tri49 Tri61 Tri91

For each code this rewrites, in `FTQCLean/Stabilizer/ColorCode<code>.lean`, the part between
`/-! ### The search -/` and `/-- A logical operator of weight`: the tables of the search
`ClusterSearch.grow` over `ColorComplex2D.clusterMatrix`, its chunks and the theorem `xDistGE`.
The search starts from every qubit; it is simulated here node for node. With `--check` it only
runs the search, and also checks that it fails when asked for a distance two larger.

The tables are data: the kernel checks every one of them, so a wrong table fails to build and
cannot prove anything false. The faces are read from the definition of the code.
"""
import re
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent / 'FTQCLean' / 'Stabilizer'
# name: distance (odd; the search runs to the even distance below it)
CODES = {'Tri49': 9, 'Tri61': 9, 'Tri91': 11}
W_FLIP = 3             # each qubit is in at most three faces
THEOREM_NODES = 5000   # nodes of the search per theorem: the kernel checks small parts faster
sys.setrecursionlimit(100000)


def popcount(x):
    return bin(x).count('1')


def build(name):
    path = ROOT / f'ColorCode{name}.lean'
    src = path.read_text()
    n, N = map(int, re.search(r'ColorComplex2D \(Fin (\d+)\) \(Fin (\d+)\) where', src).groups())
    body = src[src.index('face := ![') + len('face := !['):]
    body = body[:body.index(']')]
    faces = [[int(x) for x in f.split(',')] for f in re.findall(r'\{([0-9, ]+)\}', body)]
    assert len(faces) == N, (name, len(faces))
    # row `c` of `clusterMatrix` is face `N - 1 - c`; row `N` is the all-ones row
    col = [sum(1 << (N - 1 - f) for f, F in enumerate(faces) if q in F) | 1 << N
           for q in range(n)]
    nbr = [sorted(faces[N - 1 - c]) for c in range(N)]
    assert max(popcount(c & ((1 << N) - 1)) for c in col) <= W_FLIP
    one = 0
    for c in col:
        one ^= c
    assert one == 1 << N, 'the all-ones vector must have no syndrome and odd parity'
    return dict(name=name, low=name[0].lower() + name[1:], n=n, N=N, d=CODES[name], col=col,
                nbr=nbr, F=(1 << N) - 1, src=src, path=path)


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
    """The depth of `frontier`, the sizes of its nodes and their cut into theorems."""
    K = D['d'] - 3
    for depth in range(4):
        fr = expand_branch(D, lambda c, E: expand(D, depth, K, c, E), range(D['n']), 0)
        sizes = []
        for k, s, E in fr:
            cnt = [0]
            assert grow(D, k, s, E, cnt), f"{D['name']}: the search fails"
            sizes.append(cnt[0])
        if max(sizes) <= THEOREM_NODES:
            break
    bounds, acc = [], 0
    for i, z in enumerate(sizes):
        if acc and acc + z > THEOREM_NODES:
            bounds.append(i)
            acc = 0
        acc += z
    bounds.append(len(sizes))
    return depth, sizes, bounds


def check(D):
    _, sizes, _ = plan(D)
    E, ok = 0, True
    for q in range(D['n']):                            # a distance two larger must fail
        ok = ok and grow(D, D['d'] - 1, D['col'][q], E | 1 << q, [0])
        E |= 1 << q
    print(f"{D['name']}: the search visits {sum(sizes)} nodes; "
          f"distance {D['d'] + 2}: {'passes (wrong!)' if ok else 'fails, as it should'}")


def big_nat(x):
    digits = []
    while x:
        digits.append(x & ((1 << 256) - 1))
        x >>= 256
    toks = ['0x%064x' % v for v in reversed(digits or [0])]
    return '  ClusterSearch.ofDigits256\n    [' + ',\n     '.join(toks) + ']'


def write(D, depth, sizes, bounds):
    name, low, n, N, d = D['name'], D['low'], D['n'], D['N'], D['d']
    W = N + 1
    S = max(len(L) for L in D['nbr'])
    colT = sum(c << (W * q) for q, c in enumerate(D['col']))
    nbT = sum((L[t] if t < len(L) else 255) << (8 * (S * c + t))
              for c, L in enumerate(D['nbr']) for t in range(S))
    shifts = textwrap.fill('[' + ', '.join(['x % 256'] + [f'(x >>> {8 * t}) % 256'
                                                     for t in range(1, S)]) + f'].filter (· < {n})',
                           100, initial_indent='  ', subsequent_indent='    ')
    F = f'2 ^ {N} - 1'
    thms, a = [], 0
    for t, b in enumerate(bounds):
        thms.append(f'''/-- The open nodes `{a}` to `{b - 1}` ({sum(sizes[a:b])} nodes). -/
theorem search{t} : ∀ x ∈ (frontier.drop {a}).take ({b} - {a}),
    ClusterSearch.grow col nbr ({F}) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel
''')
        a = b
    bs = textwrap.fill('(bs := [' + ', '.join(map(str, bounds)) + '])', 100,
                       initial_indent='    ', subsequent_indent='      ')
    ch = textwrap.fill('⟨' + ', '.join([f'search{j}' for j in range(len(bounds))] +
                                       ['frontier_drop']) + '⟩', 100,
                       initial_indent='    ', subsequent_indent='      ')
    block = f'''/-! ### The search -/

/-- The codes of the qubits under `clusterMatrix`, `{W}` bits each. -/
def colTable : ℕ :=
{big_nat(colT)}

/-- The code of a qubit: its faces, in the opposite order, and its parity. -/
def col (q : ℕ) : ℕ := (colTable >>> ({W} * q)) % 2 ^ {W}

theorem matrixCode_single (i : Fin {n}) :
    ClusterSearch.matrixCode {low}.clusterMatrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one, ColorComplex2D.clusterMatrix,
    {low}_checkMatrix_eq]
  revert i
  decide +kernel

theorem maskCode_one : ClusterSearch.maskCode col {n} (2 ^ {n} - 1) = 2 ^ {N} := by
  decide +kernel

/-- The qubits of the faces, in the opposite order, a byte each, `{S}` per face. -/
def nbrTable : ℕ :=
{big_nat(nbT)}

/-- The qubits of a face of the search. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> ({8 * S} * c)
{shifts}

theorem nbr_spec : ∀ (i : Fin {n}) (c : Fin {N}), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin {n}, SyndromeSearch.pop {N} (col i &&& ({F})) ≤ 3 := by
  decide +kernel

/-- The open nodes of the search {depth} level{'s' if depth != 1 else ''} below the qubits. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr ({F}) 3 {depth} {d - 3}) col
    (List.range {n}) 0

theorem frontier_drop : frontier.drop {bounds[-1]} = [] := by
  decide +kernel

{chr(10).join(thms)}
theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr ({F}) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr ({F}) 3 x.1 x.2.1 x.2.2 = true)
{bs}
{ch}

/-- **No logical operator of weight below {d}**: the search shows weight at least {d - 1}, and the
logical operators have odd weight. -/
theorem xDistGE : {low}.toCSSCode.XDistGE {d} :=
  {low}.xDistGE_succ_of_even (by rw [Fintype.card_fin]; decide) {low}_numLogical ⟨{(d - 1) // 2}, rfl⟩
    ({low}.xDistGE_of_grow {low}_numLogical (D := {d - 3}) matrixCode_single maskCode_one
      (fun i c hc h => nbr_spec i ⟨c, hc⟩ h) pop_col_le
      (ClusterSearch.branch_grow_of_expand (D := {depth}) grow_frontier))

'''
    src = D['src']
    a = src.index('/-! ### The code of a vector') if '/-! ### The code of a vector' in src \
        else src.index('/-! ### The search -/')
    b = src.index('/-- A logical operator of weight')
    src = src[:a] + block + src[b:]
    src = src.replace('import FTQCLean.Stabilizer.SyndromeSearch\n',
                      'import FTQCLean.Stabilizer.ColorCodeCluster\n')
    doc = (f'''The search `ClusterSearch.grow` grows the clusters of flipped faces from every qubit in turn
(`ColorComplex2D.xDistGE_of_grow`); it visits {sum(sizes)} nodes and shows that the logical
operators have weight at least `{d - 1}`. They have odd weight, which gives `{d}`
(`ColorComplex2D.xDistGE_succ_of_even`), and a logical operator of weight `{d}` gives the upper
bound. The tables of the search are written by `tools/color_cluster_search.py`.''')
    src = re.sub(r'(\n\n)(The qubits are numbered|The search `ClusterSearch\.grow`)'
                 r'.*?(?=\n\n## Main statements)', lambda m: m.group(1) + doc, src, count=1,
                 flags=re.S)
    D['path'].write_text(src)


def main(argv):
    only_check = '--check' in argv
    for name in (a for a in argv if a != '--check'):
        D = build(name)
        if only_check:
            check(D)
            continue
        depth, sizes, bounds = plan(D)
        write(D, depth, sizes, bounds)
        print(f'{name}: {sum(sizes)} nodes, depth {depth}, {len(bounds)} theorems')


if __name__ == '__main__':
    main(sys.argv[1:])
