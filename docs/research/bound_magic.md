# Bound magic: notes

Branch `claude/bound-magic-lean`. Source: Kitzinger, Eisert, Kunjwal, *Bound magic in
multi-qubit systems*, arXiv:2611.34872 (cited below as KEK).

## Formalized (Lean, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only)

Modules in `FTQCLean/Quantum/BoundMagic/`:

| KEK statement | Lean | File |
|---|---|---|
| Definition of `PPT_n`, `B_n` | `IsPPTPauli`, `boundSet` | `Basic.lean` |
| `P_a^T = θ_a P_a` | `transpose_pauli` | `Basic.lean` |
| Thm 1 (ii) Clifford closure | `conj_mem_boundSet` | `Clifford.lean` |
| Thm 1 (vi) `STAB_n ⊆ B_n` | `stabSet_subset_boundSet` | `Clifford.lean` |
| Thm 1 (i) tensor stability | `tensorOp_mem_boundSet` | `Tensor.lean` |
| Thm 1 (iii) appending `|0⟩` | `tensorOp_zeroState_mem_boundSet` | `Tensor.lean` |
| Thm 1 (iv) discarding qubits | `partialTrace_mem_boundSet` | `Register.lean` |
| Thm 1 (v) measurement (computational basis) | `isInCone_measure`, `isInCone_project` | `Register.lean` |
| Prop 1 (PPT criterion), both directions | `isPPTPauli_iff`, `transpose_pauliChannel_eq` | `Criterion.lean` |
| Thm 1 (vi) `B_1 =` octahedron | `mem_boundSet_unit_iff` | `Octahedron.lean` |
| flag channel is PPT | `isPPTPauli_flagRates` (every `n ≥ 2`) | `Flag.lean` |
| `ρ_B ∈ B_n`, `ρ_B ∉ STAB_n` | `rhoB_mem_boundSet`, `rhoB_not_mem_stabSet` (odd `n ≥ 3`) | `Example.lean` |
| relabelling qubits keeps `B` | `relabel_mem_boundSet` | `Relabel.lean` |
| Corollary (bound magic) | `bound_magic`, `Reach.isInCone` | `Main.lean` |

Measurement and discarding are proved for a register `κ` of any size split off as `ι ⊕ κ`, not
only for one qubit. Item (v) is proved for computational-basis measurement, which with Clifford
closure covers KEK's definition of stabilizer operations; the reduction of an arbitrary Pauli
measurement to a `Z` measurement by a Clifford is not formalized.

Not formalized: that the octahedron is the convex hull of the Clifford orbit of `|0⟩` (the
standard description of `STAB_1`; `B_1 =` octahedron and `STAB_1 ⊆ B_1` are proved);
`B_2 = STAB_2` (KEK verified it numerically only);
Reichardt's reduction of `n`-qubit pure magic to one qubit, which KEK use to pass from a
single-qubit target to any pure target.

## Findings

1. **Flag channel for every `n ≥ 2`.** KEK state the PPT property of the flag channel for odd
   `n`. The proof here (eigenvalue `0` on every Pauli with an odd number of `Y`, by character
   sums) works for every `n ≥ 2`. Minor.
2. **The odd-`n` restriction is real for this family, at least at `n = 4`.** KEK say odd `n` is
   needed only for their irrationality argument. Numerically (LP over the 36720 pure
   stabilizer states of 4 qubits) the flag state `ρ_B` for `n = 4` lies in `STAB_4` (largest
   scaling towards the maximally mixed state that stays in `STAB_4`: 1.0000), whereas for
   `n = 3` the same LP gives 0.9115 (outside). For `n = 2` it is in `STAB_2`, as it must be.
   Numerical only; scripts were throwaway (seesaw + `scipy.optimize.linprog`).

## Conjecture `EB_conjecture` (entanglement-breaking Pauli outputs = `STAB_n`)

Reformulation (paper proof, not in Lean). The Choi state of a Pauli channel is Bell diagonal
and invariant under the twirl by `P ⊗ P̄`; a separable Bell-diagonal state is the twirl of a
mixture of products `α ⊗ β`. Hence entanglement-breaking Pauli channels are the mixtures of the
channels `Λ_{α,γ}` with Pauli eigenvalues `λ_P = tr(αP) tr(γP)` (`α`, `γ` states), and the
conjecture is equivalent to:

> for all `n`-qubit states `α, γ, ρ`, the operator `τ` with Pauli coefficients
> `tr(τP) = tr(αP) tr(γP) tr(ρP)` lies in `STAB_n`.

Equivalently `tr(Π_4 (α ⊗ γ ⊗ ρ ⊗ W)) ≥ 0` for every stabilizer witness `W`, with
`Π_4 = 4^{-n} ∑_P P^{⊗4}` (the projector of Gross–Nezami–Walter's Clifford commutant).

* `n = 1`: `∑|α_P γ_P ρ_P| ≤ ∑|α_P γ_P| ≤ 1` by Cauchy–Schwarz, so true.
* If one of `α, γ, ρ` is a pure stabilizer state with stabilizer group `S` and syndrome `k₀`,
  then `τ = ∑_{k,l} a_k r_l |k + l + k₀⟩⟨k + l + k₀|` in the eigenbasis of `S`, where `a`, `r`
  are the syndrome distributions of the other two states: a mixture of stabilizer states. So the
  conjecture holds when one factor is a stabilizer state.
* Numerics: seesaw over pure `α, γ, ρ` against the LP witness of `STAB_n`: `n = 3`, 120 runs;
  `n = 4`, 20 runs; plus all triples from `{T^{⊗n}, H^{⊗n}, CCZ, W, φ_+}` for `n = 3, 4`. No
  violation found. Consistent with KEK's numerical evidence; no proof and no counterexample.

## Ideas that did not work (one line each)

* `B_2 = STAB_2` by a conceptual argument: not found in this session.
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
