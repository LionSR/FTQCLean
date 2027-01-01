/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.BathAmplitudes

/-!
# The threshold argument for amplitudes bounded on a subset of the locations

`BathAmplitudes.traceDistance_le_of_amplitudes` needs the bound `p ^ #S` for the sums over the fault
paths that contain `S`, for **every** set `S`. If some locations carry noise of any strength (forced
faults, `FTQCLean.FT.Hamiltonian.FaultPaths.ForcedAmplitudes`), the bound holds only for the sets
`S` of the other locations. It is enough, if the event of a failure has an expansion that uses only
those sets.

## Main statements

* `SignedNoise.Expands.norm_sum_le_on`: the weighted sum over fault paths, for weights that are
  bounded on the subsets of `V` only and an expansion that uses subsets of `V`.
* `BathAmplitudes.traceDistance_le_of_amplitudes_on`: **the threshold argument with the bound on the
  subsets of `V` only.** The indicator of the bad event is replaced by any function `f` with an
  expansion of weight `ε`, such that every fault path with `f Φ ≠ 1` restores `ψ`.
-/

open Finset Matrix SignedNoise LocationChannels

namespace SignedNoise

variable {Loc : Type*} {p : ℝ} {V : Set Loc} {f : Finset Loc → ℝ} {ε : ℝ}

/-- **The sum over fault paths**, weighted with a function with an expansion in the subsets of `V`,
for weights that are bounded on the subsets of `V`. -/
theorem Expands.norm_sum_le_on [Fintype Loc] [DecidableEq Loc] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Finset Loc → X} {C : ℝ}
    (hW : ∀ S : Finset Loc, (∀ l ∈ S, l ∈ V) → ‖∑ Φ with S ⊆ Φ, W Φ‖ ≤ C * p ^ #S)
    (hC : 0 ≤ C) (h : Expands p V f ε) : ‖∑ Φ, f Φ • W Φ‖ ≤ C * ε := by
  obtain ⟨ι, _, a, S, h1, h2, h3⟩ := h
  have h4 : ∑ Φ, f Φ • W Φ = ∑ i, a i • ∑ Φ with S i ⊆ Φ, W Φ := by
    simp only [h2, sum_smul, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    by_cases h5 : S i ⊆ Φ
    · rw [ind_true h5, ite_eq_left h5, mul_one]
    · rw [ind_false h5, ite_eq_right h5, mul_zero, zero_smul]
  rw [h4]
  refine (_root_.norm_sum_le _ _).trans ?_
  calc ∑ i, ‖a i • ∑ Φ with S i ⊆ Φ, W Φ‖ ≤ ∑ i, |a i| * (C * p ^ #(S i)) := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hW _ (h1 i)
    _ = C * ∑ i, |a i| * p ^ #(S i) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ C * ε := mul_le_mul_of_nonneg_left h3 hC

end SignedNoise

namespace BathAmplitudes

variable {K N : Type} [Fintype K] [Fintype N] [DecidableEq N]

/-- **The threshold argument for amplitudes bounded on the subsets of `V`.** `y Φ k` is the
amplitude of the fault path `Φ` for the index `k`. The sums over the paths that contain a set
`S ⊆ V` are bounded by `p ^ #S`; nothing is assumed for other sets. If `f` has an expansion of
weight `ε` in the subsets of `V`, and every fault path with `f Φ ≠ 1` gives a multiple of `ψ`, the
state of the system has trace distance at most `3 ε` to `ψ`. -/
theorem traceDistance_le_of_amplitudes_on {Loc : Type} [Fintype Loc] [DecidableEq Loc]
    {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {y : Finset Loc → K → N → ℂ} {p ε : ℝ} {V : Set Loc}
    (hy : ∀ S : Finset Loc, (∀ l ∈ S, l ∈ V) →
      nsq (fun k => ∑ Φ with S ⊆ Φ, y Φ k) ≤ (p ^ #S) ^ 2) (hp : 0 ≤ p)
    {f : Finset Loc → ℝ} (hbad : Expands p V f ε)
    (hgood : ∀ Φ, f Φ ≠ 1 → ∀ k, ∃ c : ℂ, y Φ k = c • ψ)
    (h1 : ∑ k, star (∑ Φ, y Φ k) ⬝ᵥ ∑ Φ, y Φ k = 1) :
    traceDistance (vecMulVec ψ (star ψ))
      (∑ k, vecMulVec (∑ Φ, y Φ k) (star (∑ Φ, y Φ k))) ≤ 3 * ε := by
  classical
  let Y : Finset Loc → EuclideanSpace ℂ (K × N) := fun Φ => WithLp.toLp 2 fun q => y Φ q.1 q.2
  have hnorm : ∀ u : K → N → ℂ, ‖(WithLp.toLp 2 fun q : K × N => u q.1 q.2 :
      EuclideanSpace ℂ (K × N))‖ ^ 2 = nsq u := by
    intro u
    rw [EuclideanSpace.norm_sq_eq, nsq_eq, Fintype.sum_prod_type]
  have hsum : ∀ (s : Finset (Finset Loc)) (g : Finset Loc → ℝ), ∑ Φ ∈ s, g Φ • Y Φ =
      WithLp.toLp 2 fun q : K × N => (∑ Φ ∈ s, (g Φ : ℂ) • y Φ q.1) q.2 := by
    intro s g
    ext q
    simp [Y, Finset.sum_apply]
  have hloc : ∀ S : Finset Loc, (∀ l ∈ S, l ∈ V) → ‖∑ Φ with S ⊆ Φ, Y Φ‖ ≤ 1 * p ^ #S := by
    intro S hS
    have h2 := hsum (univ.filter (S ⊆ ·)) fun _ => 1
    simp only [one_smul, Complex.ofReal_one] at h2
    rw [h2, one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hnorm fun k => ∑ Φ with S ⊆ Φ, y Φ k]
    exact hy S hS
  have hb := hbad.norm_sum_le_on hloc zero_le_one
  have hε : 0 ≤ ε := by
    rw [one_mul] at hb
    exact (norm_nonneg _).trans hb
  rw [one_mul, hsum] at hb
  have hgood' : ∀ Φ, ∀ k, ∃ c : ℂ, ((1 - f Φ : ℝ) : ℂ) • y Φ k = c • ψ := by
    intro Φ k
    by_cases h : f Φ = 1
    · exact ⟨0, by rw [h, sub_self, Complex.ofReal_zero, zero_smul, zero_smul]⟩
    · obtain ⟨c, hc⟩ := hgood Φ h k
      exact ⟨((1 - f Φ : ℝ) : ℂ) * c, by rw [hc, smul_smul]⟩
  choose c hc using hgood'
  refine traceDistance_le_of_bad_part hψ (b := fun k => ∑ Φ, (f Φ : ℂ) • y Φ k)
    (χ := fun k => ∑ Φ, c Φ k) (fun k => ?_) h1 hε ?_
  · rw [sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun Φ _ => ?_
    rw [← hc Φ k, ← add_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel, one_smul]
  · rw [← hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end BathAmplitudes
