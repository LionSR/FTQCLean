# Long-range correlated noise in the measurement-free 4D memory

**Status, 2026-12-25.** A proposal, paper only, written in 45 minutes. No computer check. *Since then in Lean:* Theorem 1 (`SweepRule/Unitary/LongRange.lean`), with AKP's condition at each time, and the sharpness of `α > 4` for this scheme (`LongRangeFailure.lean`, Section 4 below). *Read:* Aharonov, Kitaev, Preskill (AKP), quant-ph/0510231v1, in full (5 pages); Preskill, arXiv:1207.6131v2, Sections 1, 2 and the conclusion.
Names in `code` are in `FTQCLean/FT/`.

## Answer

**Yes, with the condition of AKP: the total strength of all couplings at one qubit is small.** For pairs with a power law `‖H_ij‖ ≤ λ (1 + d(i, j))^(−α)` on the four-dimensional lattice this is `α > 4`. The proof of `hamiltonian_threshold` uses only one property of the noise, and AKP's bound gives this property. The library already has their bound in the form
that is needed (`PeriodEvents.lean`), since it was used for the 2D memory (`FT/LocalDecoder/SweepingMachine/Environment/PowerLawMemory.lean`, Statement 25 of `local_decoders.md`).

**So this is a cheap extension, and not a deep one.** The library has the same step in 2D. New is only the 4D scheme: no measurement, no classical decoder, a reference system, a correlated initial environment.

## 1. The model and the condition of AKP

- `H = H_S + H_B + H_SB`, `H_SB = ∑_<ij> H_ij`, over *all pairs of system qubits*, always on. `H_ij` acts on the qubits `i`, `j` and on one common bath. `H_B` is arbitrary.
- *Condition* (their eq. (5)): for each qubit `i` and each time `∑_j ‖H_ij‖ t₀ < η₀`.
- *Power law* (eq. (6)): if `‖H_ij‖ < δ / |i − j|^z`, the sum converges in `D` dimensions if `z > D`. So the abstract says "faster than `1/r^D`".
- *Result:* with `η = max_i ∑_j ‖H_ij‖ t₀` (doubled for two-qubit gates), the sum of all fault paths with faults at `r` given locations has norm at most `ε^r`, `ε = O(√η)` (eqs. (21)–(24)). One term `H_ij` can account for two faults, so only the square root of the strength counts for each fault. For terms on three qubits `ε = O(η^(1/3))`.
- Then they use the threshold theorem for this "local noise", from Aliferis, Gottesman, Preskill, quant-ph/0504218: concatenated codes, `η₀ ≈ 10^(−10)`.

*Terms on `k` qubits for all `k`* are treated in Preskill, arXiv:1207.6131, Theorem 1: the strength at a qubit, `∑ ‖H_{i, i₂, …, i_k}‖ t₀`, may be at most `f_k α^k`, with a condition on `f_k`. The library has a version for a finite time step (`FT/Hamiltonian/NonMarkovian/KBodyThreshold.lean`).

**The question of the coordinator**, `‖H_set‖ ≤ η f(diameter)`, is a case of this, but not in the form in which AKP state it. They bound sums at a qubit. For all sets of at most `m` qubits and `f(r) = (1 + r)^(−α)`: a given qubit is in about `r^(4(m−1) − 1)` sets of `m` qubits with diameter `r`. So the sum converges for

    α > 4 (m − 1):    α > 4 for pairs, α > 8 for triples.

For sets of any size a bound by the diameter alone is not enough, since a ball of radius `r` has exponentially many subsets. One needs a decay in the size of the set as well.

## 2. Fault paths when a term couples distant locations

**What the proof needs from the noise.** For every step, the evolution is `∑_Φ K_Φ` over sets `Φ` of locations of the step, such that `K_Φ` has errors only on `Φ`, and for every `Q`

    ‖∑_{Φ ⊇ Q} K_Φ‖ ≤ ρ^(#Q).          (∗)

This is `PeriodAmplitudes.Amplitudes`. Nothing else is used: no independence of distant locations, no product form.

**One term, several locations.** Let `a` run over the terms, `supp a` the locations it touches, `#supp a ≤ m`. Expand in *sets of terms* `F`. The fault path of `F` is `Φ = ⋃_{a ∈ F} supp a`. For (∗) sum over all `F` that touch every location in `Q`. Choose for each location in `Q` the first term that hits it. A term can be first for up to `m` locations of `Q`. If

    ∑_{a : l ∈ supp a} ‖H_a‖ ≤ ρ^m    for every location `l`,          (∗∗)

the sum is at most `ρ^(#Q)`. This is AKP's argument, with a slightly different count. It is `PeriodEvents.norm_sum_cover_limitW_le` and `amplitudes_events` in Lean, for continuous time.

**The count of linked sets does not change.** `expands_linked` takes any weights with (∗). The rate `p` becomes `ρ`, and the condition is `ρ ≤ linkedRate`. The square root (for pairs) is the only price:

| | Condition for the strength at a qubit |
|---|---|
| `hamiltonian_threshold`: couplings on one location | `η ≤ p₀`, `p₀ = linkedRate`, about `10^(−212)` |
| pairs | `2 ∑_j ‖H_ij‖ ≤ p₀²`, about `10^(−424)` |
| at most `m` qubits in a term | `∑ ≤ p₀^m` |

AKP's own estimate for concatenated codes is `10^(−10)`. Ours is only a proof that there is a threshold.

*A point about locations.* In a step a data qubit can be in two locations: a gate, and one of its own (`Threshold.lean`). For the theorem let the couplings act on pairs of *qubits*, as AKP do, and assign the qubit `i` to its own location. Every ancilla and every data qubit is in the location with its own cell. So no factor 2 for two-qubit gates is needed. The amplitudes then live on the same locations `CLoc T L` as now.

## 3. Do the 4D geometry and Toom's rule survive correlated faults?

**Yes, and for a simple reason: Toom's rule enters only through a statement on each single fault set.** `linked_of_not_harmless` says: if `Φ` is not harmless, it contains a linked set of `n₀` faults. This holds for every `Φ`, whatever made it. A term that couples two distant locations can put two faults into `Φ` at once. Two faults, far from each other or not, are
two faults. What could go wrong is only that sets with many faults have too large an amplitude, and this is (∗).

What (∗∗) excludes is a term that hits many qubits at once with a strength that does not decrease with their number. For example, a logical operator of the code acts on `L²` qubits. A single term with this support and any fixed strength destroys the memory, and (∗∗) with fixed `m` excludes it.

**Which distance?** The condition (∗∗) does not know the geometry. The distance only enters when (∗∗) is deduced from a power law.
- On the four-dimensional lattice, with `d` the distance on the torus: a qubit has about `r³` others at the distance `r`, so `α > 4`.
- Couplings between two qubits of the same step only. All of them are written in the same coordinates, primal or dual, and the reflection between the two does not change distances. So the condition is the same in both half rounds.
- *A remark for real space.* If the `L^4` qubits are placed in a volume of three-dimensional space with bounded density, the couplings may decay with the distance in *this* space, and (∗∗) holds for `z > 3`. Then the gates of the code are not local any more. The theorem should therefore be stated for arbitrary strengths `g(i, j)` with small sums, and the power law on the
  lattice as a corollary.

**What is not covered,** as for `hamiltonian_threshold`: couplings to ancillas after they are discarded; perfect start; `L + 1` last rounds without noise on the qubits; instantaneous steps; environments of finite dimension and bounded couplings. The case of an environment correlated with the data at the start goes through as in `hamiltonian_threshold_correlated`.

## 4. Is `α > 4` sharp?

For this scheme and this class of noise, yes (`power_law_no_threshold`, proved after this note was written). In 2D the library proves that `α ≤ 2` fails (`FT/LocalDecoder/SweepingMachine/Environment/LongRangeFailure.lean`, `power_law_no_memory`). The argument carries over:

1. After the first step all `4 L^4` ancillas are in `|+⟩`, so `X_u = 1` for all of them. A distant ancilla acts on a data qubit as a fixed field.
2. Let `S` be the support of a logical operator `X̄ = ∏_{e ∈ S} X_e`, and `w(e, u) = (1 + d(e, u))^(−α)`, `W(e) = ∑_u w(e, u)`. Take the noise `∑_{e ∈ S} ∑_u (π/2) (w(e, u) / W(e)) X_e X_u ⊗ |1⟩⟨1|` in the first noise period, with one environment qubit in the state `(|0⟩ + |1⟩)/√2`.
3. `W(e)` grows as `L^(4 − α)` for `α < 4` and as `log L` for `α = 4`. So for every `λ > 0` and large `L` the terms have norm at most `λ w(e, u)`.
4. On the ancillas the evolution is `X̄`, up to a phase, if the environment is `1`, and the identity if it is `0`. The rest of the circuit has no faults and preserves encoded states. So the inputs `ψ` and `X̄ ψ` give the same output, and for one of two orthogonal code states the trace distance to the ideal output is at least `1/2`.

*What it says and what not:* the couplings are chosen to be bad, with equal signs. It is not a statement on a natural interaction. It uses that many fresh ancillas are in the same state at the same time, which is unavoidable here. AKP do not discuss `z ≤ D`.

I would prove this as a second theorem. It turns "α > 4 suffices" into a sharp condition for the model, and this is the more interesting half in my opinion. As in 2D it was to be expected.

## 5. What is new

| | AKP 2005 | Library, 2D (Statements 25, 27) | Here |
|---|---|---|---|
| Code | concatenated | 2D toric code | 4D toric code |
| Measurement, classical processing | ancillas measured or kept, processing free of faults | records and a decoder without faults, polylogarithmic memory for each site | none |
| Condition | `z > D` | `α > 2`, and sharp | `α > 4`, and probably sharp |
| Correlated initial environment, reference system | bath arbitrary | pure product state | both |
| Logical gates | universal | memory | memory |
| Bound | concatenated | `exp(−A L^(1/7)/8)` | exponent linear in `L`, but only from `L ≈ 1.3 · 10^7` |

**Compared with AKP** it is a memory and not a computer, with a much worse constant. What it adds is that long-range noise does not need a hierarchy, a measurement or a decoder: a uniform local rule in four dimensions is enough. **AKP leave no question open here**: they prove their theorem, and the condition `z > D` is stated as sufficient. So this is not the answer to an old open
question. It is their theorem for another scheme.

*Prior art, short search* (one web search, one search in an index, the notes of the library): no theorem for a topological code without measurement and a power law. Kashtikar et al., arXiv:2510.04561, have long-range correlated *stochastic* errors for expander codes (title and search result only). Dünnweber, Styliaris, Trivedi, arXiv:2601.20818, define their noise by (∗) (from our prior-art
note). With AKP's bound their 2D scheme should then also tolerate long-range couplings, though I do not know whether they say so. **This reduces the novelty.**

## 6. Plan and estimate

1. *Refactoring.* The proofs of `hamiltonian_threshold` and `hamiltonian_threshold_correlated` use the noise only to get amplitudes for each step. State both for any steps with amplitudes. The present theorems stay as they are, as corollaries.
2. *Pairs of qubits.* `IsPairNoise`†: `H_ij(t)` acts on the qubits `i`, `j` and `E` (`interactionsOn {i, j}`), self-adjoint, continuous, norm at most `g(i, j)`; `∑_j (g(i, j) + g(j, i)) ≤ ρ²`, `ρ ≤ linkedRate`. Amplitudes from `amplitudes_events`. The work is to write an operator on `{i, j}` in terms of the labels of two locations.
3. *Terms on at most `m` qubits.* The same with `ρ^m`. I would prove this one directly, with pairs as the case `m = 2`.
4. *Power law.* The number of qubits at distance `r`, the sum `∑ (r + 1)^(3 − α)`.
5. *Sharpness.*

| Part | Lines |
|---|---|
| 1. Refactoring | 30–60 |
| 2., 3. Terms on several qubits | 130–200 |
| 4. Power law, `α > 4` | 80–120 |
| **Theorem 1, total** | **240–380** |
| 5. No memory for `α ≤ 4` | 300–450 |
| **All** | **540–830** |

My estimates tend to be low. Suggested limits: 450 for Theorem 1, then a report; 950 in all. For sharpness the 2D files have 512 lines, plus `OrderedAncillas.lean`; I have not checked which parts are general.

**Risks.** Theorem 1: low. All steps exist in 2D. Step 2 has bookkeeping with phases of Pauli operators. Sharpness: medium. The circuit without faults has to be evaluated for the noise in the first step, on the state vectors of `Circuit.lean`, and the growth of `W(e)` needs a lower bound on the number of ancillas at each distance.

## 7. Recommendation

Do Theorem 1. It is cheap, and it removes a natural objection to `hamiltonian_threshold`, namely that distant qubits interact directly. Do the sharpness afterwards if the statement "exactly `α > 4`" is wanted. I would not announce either as the solution of an old problem.
