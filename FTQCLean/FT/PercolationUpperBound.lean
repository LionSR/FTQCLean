/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PercolationUpperBoundPaths
import FTQCLean.FT.PercolationUpperBoundChannels
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entanglement-breaking percolation: no quantum memory above a noise threshold

This file assembles the two halves of the entanglement-breaking percolation bound
(`docs/new-results/percolation-upper-bounds.tex`, Theorem 3.3, Corollary 3.6 and
Corollary 4.1).

* `PercolationUpperBoundChannels`: Pauli noise of error rate `p` cuts a wire segment (acts as an
  entanglement-breaking channel) with probability `r = 2 p`; dephasing with `r = 2 p`,
  depolarizing with `r = 3 q / 2`.
* `PercolationUpperBoundPaths`: in a gate graph of maximum degree `D = 2 k` whose segments are
  open with probability `a = 1 - r`, the open cluster of an input reaches `n + 1` steps forward
  with probability at most `D / (D - 1) ((D - 1) a) ^ (n + 1)`.

Here we prove:

* `gateGraph_pauli_reach_le`: the cluster bound for Pauli noise of error rate `p` on every wire
  segment of a schedule of `k`-qubit gates, with independent coins.
* `tendsto_reach_bound`: the bound tends to zero when `(D - 1) a < 1`.
* `pauli_subcritical_iff`, `depolarizing_subcritical_iff`: the subcritical regime
  `(2 k - 1)(1 - 2 p) < 1 ↔ p > (k - 1) / (2 k - 1)` and its depolarizing version
  `q > 4 (k - 1) / (3 (2 k - 1))`; for two-qubit gates `p > 1 / 3` (dephasing, or any Pauli
  noise with `p` the total error rate) and `q > 4 / 9`.
* `re_entFid_le_of_coupling`: the memory bound of Corollary 3.6, **given the coupling of
  Theorem 3.2 as a hypothesis**: if the storage channel of the circuit is the mixture
  `(1 - δ) E + δ Λ'` of a measure-and-prepare channel `E` and a channel `Λ'`, with `δ` the
  probability that the open cluster of the input reaches the readout time, then its entanglement
  fidelity is at most `1 / 2 + (D / (2 (D - 1))) ((D - 1) a) ^ (n + 1)`.

## What is not formalized

The coupling itself (the note, Theorem 3.2): conditioned on the coins and on all measurement
outcomes, the state of a circuit with a fixed schedule is a product over the open clusters of
the gate graph, so that the storage channel has the above mixture form. It is the hypothesis
`hΛ` of `re_entFid_le_of_coupling`, stated with the explicit decomposition, and is proved on
paper only. The bound `p > 1 / 4` for 1D brickwork uses Kesten's `p_c = 1 / 2` for bond
percolation on the square lattice, which is not in Mathlib; only the any-geometry
non-backtracking bound `p > 1 / 3` is formal.
-/

open Finset

namespace PercolationUpperBound

/-! ### The subcritical regime -/

/-- **Pauli noise is subcritical on a schedule of `k`-qubit gates** (the note, Corollary 4.1):
with open probability `a = 1 - 2 p`, `(2 k - 1) a < 1` iff `p > (k - 1) / (2 k - 1)`. -/
theorem pauli_subcritical_iff {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    (2 * (k : ℝ) - 1) * (1 - 2 * p) < 1 ↔ ((k : ℝ) - 1) / (2 * k - 1) < p := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < 2 * (k : ℝ) - 1 := by linarith
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- **Depolarizing noise is subcritical on a schedule of `k`-qubit gates**: with open
probability `a = 1 - 3 q / 2`, `(2 k - 1) a < 1` iff `q > 4 (k - 1) / (3 (2 k - 1))`. -/
theorem depolarizing_subcritical_iff {k : ℕ} (hk : 1 ≤ k) (q : ℝ) :
    (2 * (k : ℝ) - 1) * (1 - 3 * q / 2) < 1 ↔ 4 * ((k : ℝ) - 1) / (3 * (2 * k - 1)) < q := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < 3 * (2 * (k : ℝ) - 1) := by linarith
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- Two-qubit gates, Pauli noise (in particular dephasing): subcritical iff `p > 1 / 3`. -/
theorem pauli_subcritical_two_iff (p : ℝ) :
    (2 * ((2 : ℕ) : ℝ) - 1) * (1 - 2 * p) < 1 ↔ 1 / 3 < p := by
  rw [pauli_subcritical_iff (by norm_num)]
  norm_num

/-- Two-qubit gates, depolarizing noise `(1 - q) ρ + q I / 2`: subcritical iff `q > 4 / 9`. -/
theorem depolarizing_subcritical_two_iff (q : ℝ) :
    (2 * ((2 : ℕ) : ℝ) - 1) * (1 - 3 * q / 2) < 1 ↔ 4 / 9 < q := by
  rw [depolarizing_subcritical_iff (by norm_num)]
  norm_num

/-! ### The cluster bound for Pauli noise -/

namespace MultiGraph

variable {V Loc : Type*} [DecidableEq V] [Fintype Loc] [DecidableEq Loc] (G : MultiGraph V Loc)

open scoped Classical in
/-- **The cluster of an input dies out under Pauli noise** (the note, Theorem 3.3 with
Lemma 2.2): on a gate graph of `k`-qubit gates (every vertex of degree at most `2 k`, `k ≥ 1`),
with every wire segment open independently with probability `1 - 2 p` (the noise is Pauli of
error rate `p ≤ 1 / 2`, and its EB part, of weight `2 p`, cuts the segment), the open cluster of
`u` reaches time `τ u + n + 1` with probability at most
`(2 k / (2 k - 1)) ((2 k - 1)(1 - 2 p)) ^ (n + 1)`. -/
theorem gateGraph_pauli_reach_le {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ u, (G.incSet u).card ≤ 2 * k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V)
    (n : ℕ) :
    ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, faultWeight (fun _ => 1 - 2 * p) Φ ≤
      (2 * k : ℝ) / (2 * k - 1) * ((2 * k - 1) * (1 - 2 * p)) ^ (n + 1) := by
  have hw := isLocalStochastic_faultWeight (Loc := Loc) (p := fun _ => 1 - 2 * p)
    (fun _ => by linarith) (fun _ => by linarith)
  have h := G.prob_reach_le_pow (by linarith) hw (D := 2 * k) (by omega) hdeg hτ u n
  push_cast at h
  exact h

end MultiGraph

/-- **The cluster bound tends to zero in the subcritical regime**: if `0 ≤ (D - 1) a < 1` then
`D / (D - 1) ((D - 1) a) ^ (n + 1) → 0`. -/
theorem tendsto_reach_bound {D a : ℝ} (h0 : 0 ≤ (D - 1) * a) (h1 : (D - 1) * a < 1) :
    Filter.Tendsto (fun n : ℕ => D / (D - 1) * ((D - 1) * a) ^ (n + 1)) Filter.atTop
      (nhds 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (Filter.tendsto_add_atTop_nat 1)
  simpa using h.const_mul (D / (D - 1))

/-! ### The memory bound -/

namespace MultiGraph

variable {V Loc : Type*} [DecidableEq V] [Fintype Loc] [DecidableEq Loc] (G : MultiGraph V Loc)

open scoped Classical in
/-- **No qubit is stored for long above the threshold** (the note, Corollary 3.6), **with the
coupling of Theorem 3.2 as a hypothesis.** Let `w` be the law of the open segments, local
stochastic with rate `a`, on a gate graph of maximum degree `D ≥ 2`, and let `δ` be the
probability that the open cluster of the input `u` reaches the readout time `τ u + n + 1`.
*Assume* (`hΛ`, the coupling, proved on paper only) that the storage channel `Λ` of the circuit
is the mixture `(1 - δ) E + δ Λ'` of a measure-and-prepare channel `E` and a map `Λ'` of
entanglement fidelity at most `1`. Then the entanglement fidelity of `Λ` is at most
`1 / 2 + (1 / 2) (D / (D - 1)) ((D - 1) a) ^ (n + 1)`. -/
theorem re_entFid_le_of_coupling {w : Finset Loc → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IsLocalStochastic w fun _ => a) {D : ℕ} (hD : 2 ≤ D)
    (hdeg : ∀ u, (G.incSet u).card ≤ D) {τ : V → ℤ} (hτ : G.TimeLipschitz τ) (u : V) (n : ℕ)
    {δ : ℝ} (hδ : δ = ∑ Φ with G.ReachesTime τ u (τ u + (n + 1 : ℕ)) Φ, w Φ)
    {Λ E Λ' : UpperBounds.TwoQubit.M2 → UpperBounds.TwoQubit.M2} (hE : IsMeasurePrepare E)
    (hΛ' : (entFid Λ').re ≤ 1) (hΛ : ∀ ρ, Λ ρ = ((1 - δ : ℝ) : ℂ) • E ρ + (δ : ℂ) • Λ' ρ) :
    (entFid Λ).re ≤
      1 / 2 + (1 / 2) * ((D : ℝ) / ((D : ℝ) - 1) * (((D : ℝ) - 1) * a) ^ (n + 1)) := by
  have hδ0 : 0 ≤ δ := hδ ▸ sum_nonneg fun Φ _ => hw.nonneg Φ
  have hδ1 : δ ≤ 1 := by
    rw [hδ, ← hw.sum_eq_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ => hw.nonneg Φ
  have hδle := G.prob_reach_le_pow ha hw hD hdeg hτ u n
  rw [← hδ] at hδle
  have hfun : Λ = fun ρ => ((1 - δ : ℝ) : ℂ) • E ρ + (δ : ℂ) • Λ' ρ := funext hΛ
  rw [hfun]
  have := re_entFid_mixture_le hE hΛ' hδ0 hδ1
  linarith

end MultiGraph

end PercolationUpperBound
