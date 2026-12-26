# Long-standing open problems in quantum coding theory that admit finite certificates

Survey written December 2026. The question was which old open problems an
exact certificate (an LP or SDP dual, an exhaustive search with symmetry, an
explicit construction) could settle or advance, and what a Lean proof would
cost.

Caveats.

- codetables.de and the AME table site (tp.nt.uni-siegen.de) were blocked
  by the network policy of the session that wrote this. Neither table was
  read.
- Most 2026 sources below are arXiv preprints that have not been refereed.
- Entries marked *(unchecked)* were taken from abstracts or search snippets.
  Nobody here read those papers in full or checked their proofs.

## A. Degenerate codes beating the quantum Hamming bound

**Status.** Preprints claim the bound holds for all codes, degenerate or
not *(unchecked)*: Zhang–Chen arXiv:2606.15558 and arXiv:2606.22538, and
Grishin–Zabokritskiy arXiv:2610.30088. Lean formalizations by other groups
are listed on delphi.science.

**What certificates add.** Little. The question is claimed settled, and
formal versions already exist.

## B. Quantum MDS conjecture (maximal length)

**Status.**

- The stabilizer case is proved for q ≤ 3.
- It is open for q ≥ 4 and d ≥ 5.
- The smallest open non-additive cases are [[11,5,4]]_3 and [[11,3,5]]_3.

**What certificates add.**

- For the non-additive cases the plain Delsarte/shadow LP is useless,
  because an MDS code has a fixed weight enumerator. Only SDP or multi-copy
  constraints could help.
- For stabilizer codes with q = 4, excluding length q²+2 needs an exhaustive
  search far beyond reach.

**Lean cost.** Weeks or more, and it would only start once a certificate
had been found.

## C. AME(n,D) open entries

**Status.**

- AME(8,4) is the headline open case.
  - arXiv:2508.04777, a survey, ends with "Are there states AME(8,4) and
    AME(7,6)?".
  - arXiv:2612.03319, a reinforcement-learning search, still calls it
    open. Its best state has 68 of 70 four-party reductions maximally mixed
    *(unchecked)*.
- Recently settled *(all unchecked)*:
  - AME(7,d) exists for d ≥ 3 (arXiv:2608.01011), so AME(7,6) is settled.
  - AME(9,d) exists for d ≥ 3 (arXiv:2611.17216).
  - AME(11,d) exists for d ≥ 7 (arXiv:2612.00509).
  - AME(12,5), AME(17,11), AME(18,11), AME(17,13) and AME(18,13) are
    settled (arXiv:2608.05781).
  - AME(15,3) does not exist (arXiv:2612.37243).
- Probably open, but not checked against the table: AME(11,3), AME(8,6),
  AME(10,6) and AME(12,6).
  - Stabilizer AME(n ≥ 7, 6) states do not exist *(unchecked)*. The reasons
    are the prime-factor reduction of arXiv:2603.13442 together with the
    nonexistence of AME(n ≥ 7, 2), and also arXiv:2603.18193.
  - A stabilizer AME(11,3) would be a [[11,0,6]]_3 quantum MDS code, which
    the q = 3 result excludes.

**Stabilizer AME(8,4) is already excluded.** Ball, Moreno and Simoens,
"Stabiliser codes over fields of even order", arXiv:2401.06618 (IEEE Trans.
Inf. Theory 71 (2025) 3707), prove that no [[8,0,5]]_4 stabiliser code
exists. The abstract and introduction were checked directly. The proof is
computer-assisted and geometric: it classifies [[6,2,3]]_4, excludes
[[7,1,4]]_4, and projects.

- Through their bijection with binary codes on 16 qubits, the result covers
  every F_2-additive stabilizer state, and so also GF(4)-linear graph states
  and Hermitian self-dual [8,4,5] codes over GF(16).
- Their Section 5 also dismisses Z/4Z stabiliser codes by reduction to
  qubit codes *(not checked)*.
- arXiv:2603.18193 excludes canonical Z_4 graph states.
- arXiv:2612.03319 cites this result for its claim that 68 of 70 is the
  stabilizer optimum. Its own search is heuristic.
- The survey arXiv:2508.04777 does not cite it.

So only non-stabilizer AME(8,4) states remain open. A stabilizer search, as
first proposed here, would be redundant and was dropped after a first
version of the code was written. Settling the remaining case needs
non-stabilizer constructions or semidefinite bounds.

**Lean cost.** Formalizing the stabilizer nonexistence would mean
reproducing a computer classification of [[6,2,3]]_4 codes, and the
authors say a direct classification at n = 7, d = 4 was not feasible. The
cost is weeks, not days.

## D. Gaps in the qubit stabilizer tables closed by exact LP with shadow

**Status.** Grassl's table bounds already include the Rains LP with shadow
inequalities. The remaining gaps usually need structural arguments beyond
the LP. The table could not be read to pick targets.

**What certificates add.** Probably nothing that the LP alone can give.

## Choice

Directions taken up:

1. [[24,0,10]]: exclude automorphisms. This continues
   `selfdual24-automorphisms.md`, where automorphisms of prime order ≥ 5 are
   excluded by computer. Next steps:
   - a Lean certificate for order 23;
   - more computer work on order 3.

   This is a partial result. It does not settle whether the code exists.
2. A stabilizer AME(8,4) search was proposed. It was dropped because
   arXiv:2401.06618 already excludes every stabilizer AME(8,4); see C.
