/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Water-filling

`n` parallel Gaussian channels with noise powers `N i > 0` share a total power budget `P`.
The capacity `∑ ½ log (1 + p i / N i)` is maximized, among allocations `p ≥ 0` with
`∑ p = P`, by *water-filling*: `p i = (ν - N i)⁺` for the water level `ν` with
`∑ (ν - N i)⁺ = P`.

* `WaterFilling.optimal`: water-filling maximizes `∑ log (N i + p i)`, hence the capacity;
* `WaterFilling.exists_level`: a water level exists for every budget `P ≥ 0`;
* `WaterFilling.reverse_optimal`: dually, for parallel Gaussian sources with variances `σ² i`,
  the distortions `D i = min λ (σ² i)` minimize the rate `∑ ½ log (σ² i / D i)` at a given
  total distortion (*reverse water-filling*).

The proof uses `log x - log y ≤ (x - y) / y` and the fact that `N i + p i = max ν (N i)`.

## References

* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, §9.4.
-/

open Finset Real

namespace WaterFilling

variable {ι : Type*} (N : ι → ℝ)

/-- The water-filling allocation at level `ν`. -/
noncomputable def alloc (ν : ℝ) (i : ι) : ℝ := max (ν - N i) 0

theorem alloc_nonneg (ν : ℝ) (i : ι) : 0 ≤ alloc N ν i := le_max_right _ _

theorem N_add_alloc (ν : ℝ) (i : ι) : N i + alloc N ν i = max ν (N i) := by
  unfold alloc
  rcases le_total ν (N i) with h | h
  · rw [max_eq_right (by linarith), max_eq_right h]; ring
  · rw [max_eq_left (by linarith), max_eq_left h]; ring

/-- **Water-filling is optimal.** -/
theorem optimal [Fintype ι] (hN : ∀ i, 0 < N i) {ν : ℝ} (hν : 0 < ν) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = ∑ i, alloc N ν i) :
    ∑ i, log (N i + p i) ≤ ∑ i, log (N i + alloc N ν i) := by
  have key : ∀ i, log (N i + p i) - log (N i + alloc N ν i) ≤ (p i - alloc N ν i) / ν := by
    intro i
    have hpos : 0 < N i + p i := by linarith [hN i, hp i]
    rw [N_add_alloc]
    have hm : 0 < max ν (N i) := lt_max_of_lt_left hν
    rw [← log_div hpos.ne' hm.ne']
    refine (log_le_sub_one_of_pos (div_pos hpos hm)).trans ?_
    rw [div_sub_one hm.ne']
    unfold alloc
    rcases le_total ν (N i) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      rw [show N i + p i - N i = p i by ring, sub_zero]
      exact div_le_div_of_nonneg_left (hp i) hν h
    · rw [max_eq_left h, max_eq_left (by linarith)]
      apply le_of_eq; ring
  have := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, hsum, sub_self, zero_div] at this
  linarith

theorem continuous_total [Fintype ι] : Continuous fun ν => ∑ i, alloc N ν i :=
  continuous_finsetSum _ fun _ _ => (continuous_id.sub continuous_const).max continuous_const

/-- **A water level exists** for every budget `P ≥ 0`. -/
theorem exists_level [Fintype ι] [Nonempty ι] (hN : ∀ i, 0 < N i) {P : ℝ} (hP : 0 ≤ P) :
    ∃ ν, 0 < ν ∧ ∑ i, alloc N ν i = P := by
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ N univ_nonempty
  obtain ⟨i₁, -, hi₁⟩ := exists_max_image univ N univ_nonempty
  have h0 : ∑ i, alloc N (N i₀) i = 0 :=
    sum_eq_zero fun i _ => max_eq_right (by linarith [hi₀ i (mem_univ _)])
  have h1 : P ≤ ∑ i, alloc N (N i₁ + P) i := by
    calc P = alloc N (N i₁ + P) i₁ := by unfold alloc; rw [max_eq_left (by linarith)]; ring
      _ ≤ ∑ i, alloc N (N i₁ + P) i :=
        single_le_sum (fun i _ => alloc_nonneg N _ i) (mem_univ i₁)
  have hle : N i₀ ≤ N i₁ + P := by linarith [hi₁ i₀ (mem_univ _)]
  obtain ⟨ν, hν, he⟩ := intermediate_value_Icc hle (continuous_total N).continuousOn
    ⟨by rw [h0]; exact hP, h1⟩
  exact ⟨ν, lt_of_lt_of_le (hN i₀) hν.1, he⟩

/-! ### Reverse water-filling -/

/-- The reverse water-filling distortions `min λ (σ² i)`. -/
noncomputable def distort (σ2 : ι → ℝ) (lam : ℝ) (i : ι) : ℝ := min lam (σ2 i)

/-- **Reverse water-filling is optimal** for parallel Gaussian sources: among distortion
allocations `0 < D i ≤ σ² i` with the same total, `D i = min λ (σ² i)` maximizes
`∑ log D i`, hence minimizes the rate `∑ ½ log (σ² i / D i)`. -/
theorem reverse_optimal [Fintype ι] (σ2 : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (hσ : ∀ i, 0 < σ2 i)
    (D : ι → ℝ) (hD0 : ∀ i, 0 < D i) (hD1 : ∀ i, D i ≤ σ2 i)
    (hsum : ∑ i, D i = ∑ i, distort σ2 lam i) :
    ∑ i, log (D i) ≤ ∑ i, log (distort σ2 lam i) := by
  have key : ∀ i, log (D i) - log (distort σ2 lam i) ≤ (D i - distort σ2 lam i) / lam := by
    intro i
    have hm : 0 < distort σ2 lam i := lt_min hlam (hσ i)
    rw [← log_div (hD0 i).ne' hm.ne']
    refine (log_le_sub_one_of_pos (div_pos (hD0 i) hm)).trans ?_
    rw [div_sub_one hm.ne']
    unfold distort
    rcases le_total lam (σ2 i) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      rw [div_le_div_iff₀ (hσ i) hlam]
      nlinarith [mul_le_mul_of_nonpos_left h (show D i - σ2 i ≤ 0 by linarith [hD1 i])]
  have := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, hsum, sub_self, zero_div] at this
  linarith

end WaterFilling
