# Bound magic: notes

Branch `claude/bound-magic-lean`. Source: Kitzinger, Eisert, Kunjwal, *Bound magic in
multi-qubit systems*, arXiv:2611.34872 (cited below as KEK).

## Formalized (Lean, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only)

Modules in `FTQCLean/Quantum/BoundMagic/`:

| KEK statement | Lean | File |
|---|---|---|
| Definition of PPT_n, `B_n` | `IsPPTPauli`, `boundSet` | `Basic.lean` |
| `P_a^T = θ_a P_a` | `transpose_pauli` | `Basic.lean` |
| Thm 1 (ii) Clifford closure | `conj_mem_boundSet` | `Clifford.lean` |
| Thm 1 (vi) `STAB_n ⊆ B_n` | `stabSet_subset_boundSet` | `Clifford.lean` |
| Thm 1 (i) tensor stability | `tensorOp_mem_boundSet` | `Tensor.lean` |
| Thm 1 (iii) appending `|0⟩` | `tensorOp_zeroState_mem_boundSet` | `Tensor.lean` |
| Thm 1 (iv) discarding qubits | `partialTrace_mem_boundSet` | `Register.lean` |
| Thm 1 (v) measurement (computational basis) | `isInCone_measure`, `isInCone_project` | `Register.lean` |
| Prop 1 (PPT criterion), both directions | `isPPTPauli_iff`, `transpose_pauliChannel_eq` | `Criterion.lean` |
| Thm 1 (vi) `B_1 =` octahedron | `mem_boundSet_unit_iff` | `Octahedron.lean` |
| Thm 1 (vi) `B_1 = STAB_1` (Clifford-orbit definition) | `boundSet_unit_eq_stabSet` | `Stab1.lean` |
| flag channel is PPT | `isPPTPauli_flagRates` (every `n ≥ 2`) | `Flag.lean` |
| `ρ_B ∈ B_n`, `ρ_B ∉ STAB_n` | `rhoB_mem_boundSet`, `rhoB_not_mem_stabSet` (odd `n ≥ 3`) | `Example.lean` |
| relabelling qubits keeps `B` | `relabel_mem_boundSet` | `Relabel.lean` |
| Corollary (bound magic, 1-qubit targets) | `bound_magic`, `Reach.isInCone` | `Main.lean` |
| Reichardt reduction & all multi-qubit pure targets | `pureProj_mem_boundSet_iff_pureStab`, `exists_fidelity_gap_mem_boundSet`, `bound_magic_all`, `bound_magic_exact_all` | `MultiQubit.lean` |

Measurement and discarding are proved for a register `κ` of any size split off as `ι ⊕ κ`, not
only for one qubit. Item (v) is proved for computational-basis measurement, which with Clifford
closure covers KEK's definition of stabilizer operations; the reduction of an arbitrary Pauli
measurement to a `Z` measurement by a Clifford is not formalized.

Reichardt's reduction of `n`-qubit pure magic to one qubit (`pureProj_mem_boundSet_iff_pureStab`,
`isCompact_pptOutputs`, `bound_magic_all`, `bound_magic_exact_all` in `MultiQubit.lean`) is now
formalized for every finite register `κ` and every pure non-stabilizer target `ψ`.
Not formalized: `B_2 = STAB_2` (see the finite check below; KEK verified it numerically only).

## Findings

1. **Flag channel for every `n ≥ 2`.** KEK state the PPT property of the flag channel for odd
   `n`. The proof here (eigenvalue `0` on every Pauli with an odd number of `Y`, by character
   sums) works for every `n ≥ 2`. Minor.
2. **The odd-`n` restriction is real for this family, at least at `n = 4`.** KEK say odd `n` is
   needed only for their irrationality argument. Numerically (LP over the 36720 pure
   stabilizer states of 4 qubits) the flag state `ρ_B` for `n = 4` lies in STAB_4 (largest
   scaling towards the maximally mixed state that stays in STAB_4: 1.0000), whereas for
   `n = 3` the same LP gives 0.9115 (outside). For `n = 2` it is in STAB_2, as it must be.
   Numerical only; scripts were throwaway (seesaw + scipy.optimize.linprog).

## Conjecture `EB_conjecture` (entanglement-breaking Pauli outputs = STAB_n)

Reformulation (paper proof, not in Lean). The Choi state of a Pauli channel is Bell diagonal
and invariant under the twirl by `P ⊗ P̄`; a separable Bell-diagonal state is the twirl of a
mixture of products `α ⊗ β`. Hence entanglement-breaking Pauli channels are the mixtures of the
channels `Λ_{α,γ}` with Pauli eigenvalues `λ_P = tr(αP) tr(γP)` (`α`, `γ` states), and the
conjecture is equivalent to:

> for all `n`-qubit states `α, γ, ρ`, the operator `τ` with Pauli coefficients
> `tr(τP) = tr(αP) tr(γP) tr(ρP)` lies in STAB_n.

Equivalently `tr(Π_4 (α ⊗ γ ⊗ ρ ⊗ W)) ≥ 0` for every stabilizer witness `W`, with
`Π_4 = 4^{-n} ∑_P P^{⊗4}` (the projector of Gross–Nezami–Walter's Clifford commutant).

* `n = 1`: `∑|α_P γ_P ρ_P| ≤ ∑|α_P γ_P| ≤ 1` by Cauchy–Schwarz, so true.
* If one of `α, γ, ρ` is a pure stabilizer state with stabilizer group `S` and syndrome `k₀`,
  then `τ = ∑_{k,l} a_k r_l |k + l + k₀⟩⟨k + l + k₀|` in the eigenbasis of `S`, where `a`, `r`
  are the syndrome distributions of the other two states: a mixture of stabilizer states. So the
  conjecture holds when one factor is a stabilizer state.
* `n = 2`: settled, because entanglement-breaking Pauli channels are PPT and `B_2 = STAB_2`
  (finite check below); no separate computation needed.
* The one-factor case extends by trilinearity from a pure stabilizer state to any element of
  STAB_n (in particular any state diagonal in a stabilizer basis).
* Numerics: seesaw over pure `α, γ, ρ` against the LP witness of STAB_n: `n = 3`, 120 runs
  from random starts and 25 from perturbed `T^{⊗3}`, `H^{⊗3}`, `CCZ`, `φ_+` starts;
  `n = 4`, 20 runs; plus all triples from `{T^{⊗n}, H^{⊗n}, CCZ, W, φ_+}` for `n = 3, 4`. No
  violation found. Consistent with KEK's numerical evidence; no proof and no counterexample.

## `B_2 = STAB_2`: a finite, mostly exact check

`docs/research/noisy-gates/bound_magic_b2_check.py` (about 30 s). A facet `b + a·r ≥ 0` of STAB_2 holds on
`B_2` iff `b 1 + ∑_P a_P λ_P P ⪰ 0` for every PPT Pauli channel (eigenvalues `λ`); the operator
is affine in the channel, so the vertices of the PPT polytope suffice, and the Clifford group
reduces the facets to orbit representatives. Results: 22320 facets of STAB_2 in 8 Clifford
orbits; the PPT polytope (`p ≥ 0`, `∑p = 1`, `q ≥ 0` from Proposition 1) has 252 vertices,
with denominators 1, 4, 6; all 8 × 252 operators are positive semidefinite, checked exactly
(every principal minor computed in `ℚ(i)`). Hence `B_2 = STAB_2`.

Status: computer-assisted, not in Lean. Exact except for the completeness of the vertex list,
which comes from floating-point double description (cdd) and is confirmed by qhull (same 252
vertices); each listed vertex is checked exactly to be feasible and extreme. KEK also verified
`B_2 = STAB_2` by computer (via the extremal rays of Müller-Hermes et al. and the
Λ-polytope); this is an independent check with an exact final step, not a conceptual proof.
Many pairs are tight (minimum eigenvalue exactly 0): about 1.4 million of the 5.6 million
vertex–facet pairs.

## Ideas that did not work (one line each)

* `B_2 = STAB_2` by a conceptual argument: not found; only the finite check above.
* Constructive route "every PPT two-qubit Pauli channel is a mixture of the channels whose
  eigenvalue vector is the Pauli vector of a stabilizer state" (each of those maps every state
  into STAB_2): false, only 48 of the 252 PPT vertices have eigenvalues in STAB_2.
* A Lean proof of `B_2 = STAB_2` (not started) needs one completeness fact: either the 22320
  facets cut out STAB_2, or the PPT polytope is the convex hull of its 252 vertices. The
  cheaper is probably the latter, by Balinski's theorem: check exactly that every edge-neighbour
  of every listed vertex (through degenerate pivots) is in the list. The vertex and facet data
  are regenerated by `docs/research/noisy-gates/bound_magic_b2_check.py`.
* Two-qubit bound magic (KEK Discussion): no invariant found; not attempted beyond reading.
* Face-direction threshold (task item 3): numerical search only, negative. Known-distillable
  region used: face-twirl below 0.173 (Bravyi–Kitaev five-qubit code) or edge-twirl outside the
  octahedron edge, `|r_a| + |r_b| > 1` for some pair (Reichardt's tight edge-direction result,
  quant-ph/0608085, taken from the literature, not checked here). Random Clifford circuits
  followed by postselection of `n - 1` qubits (stabilizer reductions in Campbell–Browne normal
  form) on face states at `ε = 0.18, 0.19, 0.20`: `n = 2, 3, 4` (300 circuits each), `n = 5`
  (3000), `n = 6` (800): no output in that region. At `ε = 0.18` no output for `n ≤ 4` has
  larger octahedron norm `∑|r_a|` than the input (1.1085); the largest pair sum found (0.9546,
  `n = 4`) is attained near a stabilizer vertex, inside the octahedron. Random circuits rarely
  hit good codes, so this says little about structured protocols.

## Face (T) direction: codes with transversal order-3 Clifford

Literature (abstracts and parts of the text read): Rall, arXiv:1702.06990, searched all
[[5,1]] and some [[7,1]] codes with transversal `R` ("M3-codes"): none beats the five-qubit
code. Kalra and Prakash, arXiv:2501.10163 (v4), exhaustive search over all [[n,1]] M3-codes
with `n < 20`: none beats `(7 - √21)/14 ≈ 0.1727`; they list hypothetical weight enumerators
for `23 ≤ n ≤ 35` whose codes, if they exist, would do better (existence open). The paper
by Koutsioumpas et al. found (arXiv:2210.14066) is about the smallest code with transversal
`T`, not about thresholds.

Own check (numerical, subsumed by Kalra–Prakash for `n < 20`): random GF(4)-linear Hermitian
self-orthogonal codes (exactly the stabilizer codes invariant under `R^{⊗n}`), `n = 3, 5, 7, 9`
(3000, 3000, 3000, 1500 samples; 1, 2, 3, 5 distinct output profiles), every syndrome
postselected, any decoding Clifford (face norm `∑|r_a|` of the output). Output computed from the
signed stabilizer sums by a Walsh–Hadamard transform over syndromes; calibrated on the
five-qubit code. No code and syndrome improves a face state with `ε ≥ 0.175`. Nothing to
certify in Lean.

### Structured codes at the lengths of Kalra–Prakash's hypothetical enumerators

Threshold computed from the unsigned stabilizer enumerator by Kalra–Prakash's formula
(eqs. 2.26, 3.1, 3.6–3.11, type 5 for `n ≡ 5 mod 6`, type 1 for `n ≡ 1 mod 6`); the formula
reproduces `(7 − √21)/14 = 0.172673` for the five-qubit code and `0.17534` for their n = 23
enumerator B.2. Only the sign sector `λ(P) = i^{wt P}` (their M3-invariant projector) is used.

* All Hermitian self-orthogonal cyclic GF(4) codes of dimension `(n − 1)/2` (exact, via the
  cyclotomic cosets of 4): n = 23 (two, the GF(4) span of the even Golay subcode type, `d = 8`):
  threshold 0.1611; n = 25 (four, enumerator of the concatenated five-qubit code): threshold
  exactly 0.172673, the five-qubit value; n = 29 (two, quadratic-residue type, `d = 12`): 0.1209;
  n = 31 (eight, one enumerator, `d = 8`): no distillation. n = 35 not done (2^34 words).
* Shortened double-circulant Hermitian self-dual codes `[I | A]`, `A` a random unitary circulant,
  lengths 24, 26, 30, 32 (n = 23, 25, 29, 31; 40000 samples each; 35, 9, 4, 0 unitary circulants
  found): best thresholds 0.055, 0, 0.050, none.
* No candidate matches any Kalra–Prakash enumerator or beats 0.1727.

Nonexistence tests on their enumerators B.2–B.10: integrality and nonnegativity of the dual and
logical enumerators, divisibility by 3, success probability `A(1, i r̄(ε)) ≥ 0` on `[0, 1]`
(fine grid), `ε_out ≥ ε_max` on `[ε_max, 1 − ε_max]` (grid), and the self-dual extension of
length `n + 1` (`D_w = A_w + B_{w−1} − A_{w−1}`, which must lie in the Gleason ring
`ℂ[x² + 3y², y²(x² − y²)²]`): all nine pass all tests. The shadow gives nothing new for these
even codes. So none is excluded by these constraints; existence remains open.

### Lean estimate for `B_2 = STAB_2` (not started)

* Validity of each facet on `B_2`: for a facet witness `W`, certificates
  `E_p(W) = ∑_v p_v X_v + (∑_b q_b Y_b)ᵀ` with rational PSD `X_v`, `Y_b` (`q` linear in `p`),
  so `E(W) ⪰ 0` on all PPT channels without vertex enumeration; 8 orbit representatives × 32
  PSD certificates, plus the Clifford orbit reduction (signed-permutation action, invariance from
  `conj_mem_boundSet`, an orbit certificate for the 22320 facets). About 800–1200 lines, if
  rational SDP certificates exist (unchecked; many vertex–facet pairs are tight). Checking the
  ℚ(i) principal minors directly would cost an estimated 3–8 h of `norm_num`.
* Completeness is the obstacle: either the facets cut out STAB_2 (a certified triangulation in
  dimension 15), or the PPT polytope is the hull of its 252 vertices (Krein–Milman is in Mathlib,
  but "every extreme point is listed" needs `C(32,15)` cases or a Balinski-type argument not in
  Mathlib). Estimated 1500–3000 further lines. Total above 2000 lines; not started.
