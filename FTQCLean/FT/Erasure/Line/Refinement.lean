/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Interleaving
import FTQCLean.FT.Erasure.Capacity.OptimumBlocks
import FTQCLean.FT.Erasure.Line.Sparse

/-!
# Exact change of scale for the stabilized rate

To compare expected logical dimensions it suffices to control each
column separately. The trigger partition can follow the column offset,
so a pulse of width dℓ costs only d coarse sites. The same flags would
not in general work for all columns at once.
-/

open Filter Finset PatternLoss
open scoped Topology

namespace HazardLoss.Line

variable {w d ℓ : ℕ} {p : ℝ}

/-- The rate at resolution d can be used at every finer resolution
w ≤ dℓ with the corresponding nonempty-cell probability. -/
theorem stabilizerRate_refine (hw : 0 < w) (hspan : w ≤ d * ℓ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    stabilizerRate d (1 - (1 - p) ^ ℓ) ≤ stabilizerRate w p := by
  have hd := Nat.pos_of_mul_pos_right (hw.trans_le hspan)
  have hl := Nat.pos_of_mul_pos_left (hw.trans_le hspan)
  let u := 1 - (1 - p) ^ ℓ
  have hu : 0 ≤ u := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp))
  have hu' : u ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp') _)
  let n (m : ℕ) := (m + 2) * ℓ
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono
    (fun m => (Nat.le_add_right m 2).trans (Nat.le_mul_of_pos_right _ hl)) tendsto_id
  have h₁ := ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add 1).mul
    ((stabilizer_limit hw hp hp').1.comp ht)
  have h₂ := h₁.add (tendsto_const_div_atTop_nhds_zero_nat (4 * ((d - 1 : ℕ) : ℝ)))
  rw [add_zero, add_zero, one_mul] at h₂
  refine le_of_tendsto_of_tendsto (stabilizer_limit hd hu hu').1 h₂ ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨e, B, hsub, hμ⟩ := column_laws (N := m) (n := n m) (fun _ => le_rfl) hw hspan p
  have hcover (k A i) (hi : e (i, k) ∈ lost (window (n m) w) A) :
      i ∈ buffered m d (B k A) := by
    refine mem_union.mpr (or_iff_not_imp_right.mpr fun h => hsub k A i ?_ hi)
    have hmid := mem_interior.mp (not_not.mp (mt mem_compl.mpr h))
    omega
  have hpack := stabilizerOptimum_cover (X := buffered m d) (u := faultWeight fun _ => u)
    (v := faultWeight fun _ => p) e (fun k A => buffered m d (B k A))
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp')) hcover
    (fun k f => hμ k (fun A => f (buffered m d A)))
  rw [Fintype.card_fin] at hpack
  obtain ⟨S, hs⟩ := exists_optimum (lost (window m d)) (faultWeight fun _ => u)
  have he := (netLogical_buffered S d hu hu').trans
    (le_stabilizerOptimum (buffered m d) (faultWeight fun _ => u) S)
  rw [hs] at he
  have hscale := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg ℓ)).trans hpack
  have hfit : 0 < n m := Nat.mul_pos (by omega) hl
  have hs₁ : (m : ℝ) * score m d u =
      stabilizerOptimum (lost (window m d)) (faultWeight fun _ => u) :=
    mul_div_cancel₀ _ (by positivity)
  have hs₂ : (n m : ℝ) * score (n m) w p =
      stabilizerOptimum (lost (window (n m) w)) (faultWeight fun _ => p) :=
    mul_div_cancel₀ _ (by positivity)
  rw [← hs₁, ← hs₂, show (n m : ℝ) = (m + (2 : ℝ)) * ℓ by simp [n]] at hscale
  have hle : (m : ℝ) * score m d u - 4 * ((d - 1 : ℕ) : ℝ) ≤
      (m + (2 : ℝ)) * score (n m) w p := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < ℓ)
    linarith only [hscale]
  simp only [Function.comp_apply]
  field_simp
  linarith only [hle]

end HazardLoss.Line
