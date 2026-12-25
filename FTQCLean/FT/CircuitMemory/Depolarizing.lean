/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Degree
import FTQCLean.FT.Noise.Exclusive

/-!
# Location-wise depolarizing noise on the memory circuit

The circuit-level theorems hold for every local stochastic distribution of fault mechanisms. Here we
exhibit the standard physical model as one of them: every location of the memory circuit (a data
qubit in a round, a `CNOT`, an ancilla preparation, a readout) is faulty independently with
probability at most `p`, and a faulty location suffers exactly one of its at most `16` Pauli faults,
uniformly. Distinct faults at one location are mutually exclusive, so this noise is not independent
over mechanisms; it is exclusive noise (`FT/Noise/Exclusive.lean`), hence local stochastic with
rate `p` per mechanism.

## Main definitions

* `CSSExtraction.depolWeight`: the location-wise depolarizing noise of strength `p`.
* `CSSExtraction.clusterBound`: the upper bound of cluster decoding.
* `CSSExtraction.depolTerm`: the weight `C(N, k) (p / 16)^k (1 - p)^k` of the lower bounds.

## Main results

* `CSSExtraction.isLocalStochastic_depolWeight`: it is local stochastic with rate `p`.
* `CSSExtraction.eventually_cubic_bound_le`: below threshold the cluster bound with at most
  `K (d + 1)^3` mechanisms tends to zero with `d`.
-/

open Finset

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

variable (S T) in
/-- **Location-wise depolarizing noise**: every location of the memory circuit independently
suffers exactly one of its fault mechanisms, each with probability `p / 16`, or none. -/
noncomputable def depolWeight (p : ℝ) : Finset (Mech V S.nX S.nZ S.W T) → ℝ :=
  exclusiveWeight mechLoc fun _ => p / 16

/-- **Depolarizing noise is local stochastic** with rate `p` per fault mechanism. -/
theorem isLocalStochastic_depolWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (depolWeight S T p) fun _ => p := by
  refine (isLocalStochastic_exclusiveWeight (fun _ => by positivity) fun l => ?_).mono
    fun _ => by linarith
  rw [sum_const, nsmul_eq_mul]
  have h := card_fiber_mechLoc_le (S := S) (T := T) l
  have h' : ((univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card : ℝ) ≤ 16 := by
    exact_mod_cast h
  calc ((univ.filter fun μ : Mech V S.nX S.nZ S.W T => mechLoc μ = l).card : ℝ) * (p / 16)
      ≤ 16 * (p / 16) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ ≤ 1 := by linarith

/-- **The asymptotic tail bound**: below threshold, the cluster bound with at most `K (d + 1)^3`
fault mechanisms tends to zero with the distance. -/
theorem eventually_cubic_bound_le {K : ℝ} (hK : 0 ≤ K) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 1 ≤ d ∧ ∀ N : ℝ, N ≤ K * ((d : ℝ) + 1) ^ 3 →
      N / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ≤ ε := by
  have hΔ := memDelta_pos 4 4 4
  have hE : 0 < Real.exp 1 * (memDelta 4 4 4 : ℝ) := by positivity
  set r := 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p with hr
  have hr0 : 0 ≤ r := by positivity
  have h1r : 0 < 1 - r := one_sub_sqrt_pos_memDelta hp0 hp
  have hr1 : r < 1 := by linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (by rw [abs_of_nonneg hr0]; exact hr1)
  set δ := ε * (1 - r) * (Real.exp 1 * (memDelta 4 4 4 : ℝ)) / (8 * K + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 δ hδ)
  refine ⟨max D 1, fun d hd => ⟨by omega, fun N hc => ?_⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3 : ((d : ℝ) + 1) ^ 3 ≤ 8 * (d : ℝ) ^ 3 :=
    calc ((d : ℝ) + 1) ^ 3 ≤ (2 * (d : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 8 * (d : ℝ) ^ 3 := by ring
  have hf : (d : ℝ) ^ 3 * r ^ d < δ := hD d (le_of_max_le_left hd)
  rw [div_le_iff₀ h1r, div_mul_eq_mul_div, div_le_iff₀ hE]
  have hd0 : 0 ≤ (d : ℝ) ^ 3 * r ^ d := by positivity
  calc N * r ^ d
      ≤ (8 * K + 1) * (d : ℝ) ^ 3 * r ^ d :=
        mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hr0 d)
    _ = (8 * K + 1) * ((d : ℝ) ^ 3 * r ^ d) := by ring
    _ ≤ (8 * K + 1) * δ := mul_le_mul_of_nonneg_left hf.le (by positivity)
    _ = ε * (1 - r) * (Real.exp 1 * (memDelta 4 4 4 : ℝ)) := by
        rw [hδdef]; field_simp

/-- **The cluster bound** `M / (e Δ) · (2 e Δ)^D p^⌈D/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)` on the
decoded error of a circuit with `M` fault mechanisms, decoding-graph degree at most `Δ` and circuit
distance at least `D` under local-stochastic noise of strength `p`. -/
noncomputable def clusterBound (M : ℝ) (Δ D : ℕ) (p : ℝ) : ℝ :=
  M / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
    (1 + 2 * Real.exp 1 * (Δ : ℝ)) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p)

/-- `C(N, k) (p / 16)^k (1 - p)^k`: up to this factor depolarizing noise of strength `p` puts the
same weight on a set of `N` faults at different locations and on the empty set, split into `k` and
`N - k` faults. -/
noncomputable def depolTerm (N k : ℕ) (p : ℝ) : ℝ :=
  (N.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)

end CSSExtraction
