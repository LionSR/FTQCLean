# Self-dual additive (24, 2^24, d ≥ 9) codes over GF(4) with an automorphism of prime order p ≥ 5

Status: **computer result; the order-23 case is certified in Lean**
(`SelfDual24.exists_weight_le_eight_of_monomial`, FTQCLean/Stabilizer/CodeFamilies/SelfDual24Order23Monomial.lean,
for every automorphism of order 23, coordinate permutations combined with local GL(2,F2) maps; see
`docs/research/selfdual/sd24/order23-lean.md`). Orders 5, 7, 11 are computer results only; 2 and 3 are
open. The order-23 case is probably already in
W. C. Huffman, "Additive self-dual codes over F4 with an automorphism of odd prime order",
Adv. Math. Commun. 1 (2007) 357–398, and the other orders may be too. We could not read that paper.

## Question

Calderbank–Rains–Shor–Sloane (quant-ph/9608006) ask whether a self-dual additive (24, 2^24, 10)
code over GF(4) exists, i.e. a qubit [[24,0,10]] stabilizer state. It is still open
(Danielsen–Parker, math/0504522; Anglès Munné–Huber, arXiv:2603.19901). The F4-linear case is
excluded (Lam–Pless 1990: no Hermitian self-dual [24,12,10] code).

## Result (computer)

No self-dual additive (24, 2^24, d) code with d ≥ 9 has an automorphism of prime order p ≥ 5.

## Argument

**Reduction to permutations** (written out here; Huffman presumably uses the same). An
equivalence is τ = (π; h_1, …, h_n), v ↦ (h_i(v_{π⁻¹(i)}))_i with h_i ∈ GL(2,F2) ≅ S3 =
Sp(2,F2); it preserves the trace-symplectic form and the weight. If τ ∈ Aut(C) has prime order
p, then τ^p = 1. On a p-cycle (i_1 → … → i_p) of π, τ^p acts at i_1 by h_{i_p}⋯h_{i_1}, which is
therefore 1. Conjugating by κ = (id; k) with k_{i_1} = 1 and k_{i_{j+1}} = h_{i_j}⋯h_{i_1} makes
every local part on the cycle trivial, and κCκ⁻¹ is equivalent to C. On a fixed point h_i^p = 1 in
S3, so for p ≥ 5 the automorphism is conjugate to a pure permutation with c p-cycles and f fixed
points, cp + f = 24. (For p = 3 the fixed points may carry multiplication by ω; for p = 2 a
transposition of S3.)

**Decomposition.** Let σ be the permutation, V = (F2^2)^24 with the symplectic form, e_1 = Σ σ^i
and e_Φ = 1 + e_1 (p odd). Both are polynomials in σ, idempotent and self-adjoint, so for a
σ-invariant self-dual C, C = e_1C ⊕ e_ΦC with both parts isotropic in the orthogonal
nondegenerate pieces V_1 = e_1V and V_Φ = e_ΦV; hence dim e_1C = c + f and dim e_ΦC = c(p − 1).
The fixed part π(e_1C) is a self-dual code of length c + f. E = e_ΦC is a σ-invariant maximal
isotropic subspace of V_Φ supported on the cycles.

**Pruning (exact rational LP, `lpexact.py`, `prune2.py`).** (i) The words of e_1C that vanish on the
cycle coordinates form an additive code of length f and size ≥ 2^{f−c}; (ii) E is a nonzero
additive code of length cp and size 2^{c(p−1)}. The Delsarte LP bound for additive GF(4) codes,
solved exactly with sympy.solvers.simplex.lpmax, excludes every (p, c, f) with p ≥ 5 except
(5,4,4), (7,3,3), (11,2,2), (23,1,1), for d = 10 and for d = 9. Examples at d = 10: (5,1,19): LP
maximum 487424/5 < 2^18; (7,1,17): 186368/29 < 2^16; (11,1,13): 40 < 2^12; (5,2,14): 160 < 2^12.

**Searches.** In every remaining case E alone already contains a word of weight ≤ 8.

| p | (c, f) | structure of E | enumerated | E with d ≥ 9 |
|---|---|---|---|---|
| 23 | (1, 1) | x²³−1 = (x+1)g g*; E = E1 ⊕ (E1^⊥ ∩ V_g*), E1 ⊆ F_{2^11}^2 | 2051 E × 15 fixed parts (`p23.py`, full code, `docs/research/selfdual/sd24/mind.c`) | 0 (max d = 8) |
| 11 | (2, 2) | Hermitian Lagrangian in F_1024^4 (conj x ↦ x^32) | 9 charts, all 1,081,377 subspaces (`docs/research/selfdual/sd24/p11.c`; coverage `docs/research/selfdual/sd24/cov11.c`) | 0 |
| 7 | (3, 3) | x⁷−1 = (x+1)g g*; E1 any F_8-subspace of F_8^6 | all 195,118,127 RREFs (`docs/research/selfdual/sd24/p7.c`) | 0 |
| 5 | (4, 4) | Hermitian Lagrangian in F_16^8 (conj t ↦ t^4) | 81 charts, Hermitian graphs, row-wise backtracking with ζ-symmetry (`docs/research/selfdual/sd24/p5.c`) | 0 |

Charts: Lagrangians written as graphs {(a, aA)}, A Hermitian, after a local Clifford on each cycle.
Coverage: every Lagrangian is transverse to one of the 2^c coordinate Lagrangians (Arnold's lemma),
and these are among the charts; for p = 11 the count of distinct subspaces matches
(q+1)(q³+1) = 1,081,377, and for p = 5 a random sample of 300 Lagrangians was covered. Sanity:
at d = 8 the p = 7 and p = 5 searches have many survivors; sampled E are isotropic of full rank
(`chk11.py`, `chk5.py`).

## Not done

p = 3 (18 cases (c, f1, f2) survive both exact bounds; E is a Hermitian Lagrangian in up to
F4^22) and p = 2 (no semisimple splitting). Lean certification: done for p = 23; the searches for
p = 5, 7, 11 are too large for the kernel without a symmetry reduction and a
proof that the representatives cover all cases.
