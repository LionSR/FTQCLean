/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PercolationUpperBound

/-!
# Solution: entanglement-breaking percolation, an upper bound on the noise threshold

Aharonov, *Quantum to classical phase transition in noisy quantum computers*, quant-ph/9910081,
shows that a noisy quantum circuit without fresh qubits behaves classically above a noise level,
by a percolation argument on the circuit. The statements below give the any-geometry
non-backtracking version of that argument for circuits with a fixed schedule of `k`-qubit gates,
with measurements and classical feedforward allowed: a Pauli channel cuts a wire segment with
probability `2 p_err`, and the open cluster of an input then dies out at an exponential rate in
time when `(2 k - 1)(1 - 2 p) < 1`, that is `p > 1 / 3` for two-qubit gates.

The model:

* The gate graph (`PercolationUpperBound.MultiGraph`, in
  `FTQCLean.FT.PercolationUpperBoundPathsDefs`): vertices are the gates, preparations,
  measurements and inputs, edges are the wire segments, given by their two ends; parallel edges
  are allowed. `incSet u` is the set of edges at `u`, so a `k`-qubit gate has
  `(incSet u).card = 2 k`. A time function `τ` is `TimeLipschitz` when it changes by at most one
  along every edge. `ReachesTime τ u T Φ` says that some walk from `u` along edges of `Φ` (the
  open segments) ends at a vertex of time at least `T`.
* The law `w` of the random set of open segments is local stochastic with rate `a`
  (`IsLocalStochastic w fun _ => a`, from `FTQCLean.FT.Noise.LocalStochastic`): every given set
  `S` of segments is contained in the open set with probability at most `a ^ |S|`.
  `faultWeight (fun _ => a)` is the law of independent coins open with probability `a`.
* Qubit channels (`FTQCLean.FT.PercolationUpperBoundChannelsDefs`): `pauliChannel p` is
  `ρ ↦ ∑ₐ pₐ σₐ ρ σₐ`; `dephaseAxis a` is the complete dephasing `ρ ↦ (ρ + σₐ ρ σₐ) / 2`;
  `ebPart c = ∑_{a ∈ nonId} cₐ dephaseAxis a` with `nonId = {1, 2, 3}`; `dephasing p` is
  `ρ ↦ (1 - p) ρ + p Z ρ Z`. `IsMeasurePrepare E` says that `E ρ = ∑ⱼ Tr (Fⱼ ρ) σⱼ` for a POVM
  `F` and states `σ` (an entanglement-breaking channel). `entFid E` is the entanglement fidelity
  `⟨Φ| (id ⊗ E)(Φ) |Φ⟩` with the maximally entangled state `Φ`.

`M2`, `pauli` and `IsState` are those of `UpperBounds.TwoQubit`, imported from the older module
`FTQCLean.FT.UpperBounds`, which also holds proofs.

**The coupling is a hypothesis.** The last statement, `percolation_re_entFid_le_of_coupling`,
takes as the hypothesis `hΛ` that the storage channel of the circuit is the mixture
`(1 - δ) E + δ Λ'` of a measure-and-prepare channel `E` and a map `Λ'`, with `δ` the probability
that the open cluster of the input reaches the readout time. This is the coupling of the note
`docs/new-results/percolation-upper-bounds.tex`, Theorem 3.2, proved on paper only.

Each statement is copied from `Challenge.lean` and proved by the theorem of the library in
`FTQCLean.FT.PercolationUpperBoundPaths`, `FTQCLean.FT.PercolationUpperBoundChannels` or
`FTQCLean.FT.PercolationUpperBound`.
-/

open Finset PercolationUpperBound

namespace FTQCComparator

open scoped Classical in
/-- **The cluster of a vertex dies out in time.** In a multigraph of maximum degree `D ≥ 2`
whose open edges have a local stochastic law with rate `a ≥ 0`, the open cluster of `u` reaches
time `τ u + n + 1` with probability at most `(D / (D - 1)) ((D - 1) a) ^ (n + 1)`. -/
theorem percolation_prob_reach_le_pow {V Loc : Type*} [DecidableEq V] (G : MultiGraph V Loc)
    [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IsLocalStochastic w fun _ => a) {D : ℕ} (hD : 2 ≤ D)
    (hdeg : ∀ u, (G.incSet u).card ≤ D) {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V) (n : ℕ) :
    ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, w Φ ≤
      (D : ℝ) / ((D : ℝ) - 1) * (((D : ℝ) - 1) * a) ^ (n + 1) :=
  G.prob_reach_le_pow ha hw hD hdeg hτ u n

open scoped Classical in
/-- **The cluster of an input dies out under Pauli noise.** On a gate graph of `k`-qubit gates
(every vertex of degree at most `2 k`, `k ≥ 1`), with every wire segment open independently with
probability `1 - 2 p` (Pauli noise of error rate `0 ≤ p ≤ 1 / 2`, whose entanglement-breaking
part, of weight `2 p`, cuts the segment), the open cluster of `u` reaches time `τ u + n + 1` with
probability at most `(2 k / (2 k - 1)) ((2 k - 1)(1 - 2 p)) ^ (n + 1)`. -/
theorem percolation_gateGraph_pauli_reach_le {V Loc : Type*} [DecidableEq V] [Fintype Loc]
    [DecidableEq Loc] (G : MultiGraph V Loc) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ u, (G.incSet u).card ≤ 2 * k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V) (n : ℕ) :
    ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, faultWeight (fun _ => 1 - 2 * p) Φ ≤
      (2 * k : ℝ) / (2 * k - 1) * ((2 * k - 1) * (1 - 2 * p)) ^ (n + 1) :=
  G.gateGraph_pauli_reach_le hk hdeg hp0 hp1 hτ u n

/-- **Dephasing has entanglement-breaking weight `2 p`**:
`(1 - p) ρ + p Z ρ Z = (1 - 2 p) ρ + 2 p Δ_Z ρ`, with `Δ_Z` the complete dephasing. -/
theorem percolation_dephasing_eq (p : ℝ) (ρ : UpperBounds.TwoQubit.M2) :
    dephasing p ρ = ((1 - 2 * p : ℝ) : ℂ) • ρ + ((2 * p : ℝ) : ℂ) • dephaseAxis 3 ρ :=
  PercolationUpperBound.dephasing_eq p ρ

/-- **Every Pauli channel has entanglement-breaking weight `2 p_err`**: for probabilities with
`∑ₐ pₐ = 1`, `∑ₐ pₐ σₐ ρ σₐ = (1 - 2 p_err) ρ + ∑_{a ≠ 0} 2 pₐ Δₐ ρ`, with
`p_err = ∑_{a ≠ 0} pₐ` and `Δₐ` the complete dephasing along the axis `a`. -/
theorem percolation_pauliChannel_eq {p : Fin 4 → ℝ} (hp : ∑ a, p a = 1)
    (ρ : UpperBounds.TwoQubit.M2) :
    pauliChannel p ρ =
      ((1 - 2 * ∑ a ∈ nonId, p a : ℝ) : ℂ) • ρ + ebPart (fun a => 2 * p a) ρ :=
  PercolationUpperBound.pauliChannel_eq hp ρ

open scoped Classical in
/-- **No qubit is stored for long above the threshold, given the coupling as a hypothesis.**
Let `w` be the law of the open segments, local stochastic with rate `a ≥ 0`, on a gate graph of
maximum degree `D ≥ 2`, and let `δ` be the probability that the open cluster of the input `u`
reaches the readout time `τ u + n + 1`. *Assume* (`hΛ`, the coupling of
`docs/new-results/percolation-upper-bounds.tex`, Theorem 3.2, which is not formalized) that the
storage channel `Λ` is the mixture `(1 - δ) E + δ Λ'` of a measure-and-prepare channel `E` and a
map `Λ'` of entanglement fidelity at most `1`. Then the entanglement fidelity of `Λ` is at most
`1 / 2 + (1 / 2) (D / (D - 1)) ((D - 1) a) ^ (n + 1)`. -/
theorem percolation_re_entFid_le_of_coupling {V Loc : Type*} [DecidableEq V] [Fintype Loc]
    [DecidableEq Loc] (G : MultiGraph V Loc) {w : Finset Loc → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IsLocalStochastic w fun _ => a) {D : ℕ} (hD : 2 ≤ D)
    (hdeg : ∀ u, (G.incSet u).card ≤ D) {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V) (n : ℕ)
    {δ : ℝ} (hδ : δ = ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, w Φ)
    {Λ E Λ' : UpperBounds.TwoQubit.M2 → UpperBounds.TwoQubit.M2} (hE : IsMeasurePrepare E)
    (hΛ' : (entFid Λ').re ≤ 1) (hΛ : ∀ ρ, Λ ρ = ((1 - δ : ℝ) : ℂ) • E ρ + (δ : ℂ) • Λ' ρ) :
    (entFid Λ).re ≤
      1 / 2 + (1 / 2) * ((D : ℝ) / ((D : ℝ) - 1) * (((D : ℝ) - 1) * a) ^ (n + 1)) :=
  G.re_entFid_le_of_coupling ha hw hD hdeg hτ u n hδ hE hΛ' hΛ

end FTQCComparator
