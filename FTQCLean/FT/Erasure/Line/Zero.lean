/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Protection
import FTQCLean.FT.Noise.TailBounds.RunCover
import FTQCLean.Quantum.Channel.Erasure.PatternCapacity

/-!
# The high-loss threshold on an open chain

For (w + 1)p ≥ 1 a joint interval cover leaves at most 2(w−1)
common survivors, irrespective of chain length. The no-cloning bound
therefore gives zero quantum capacity, even for general quantum
encoders and decoders. The ends really can behave differently from
the bulk, so the finite statement retains the boundary term.
-/

open Finset Filter PatternLoss

namespace HazardLoss.Line

variable {n w : ℕ} {p : ℝ}

private theorem common_survivors_le (hw : 0 < w)
    {A C : Finset (Fin (n + 1 - w))}
    (h : ∀ a : ℕ, a + w ≤ n + 1 - w → ∃ j ∈ A ∪ C, a ≤ j.val ∧ j.val < a + w) :
    #(lost (window n w) A ∪ lost (window n w) C)ᶜ ≤ 2 * (w - 1) := by
  refine (card_le_card ?_).trans (card_ends_le n (w - 1))
  refine compl_le_compl fun i hi => ?_
  have hi' := mem_interior.1 hi
  obtain ⟨j, hj, hu, hl⟩ := h (i.val + 1 - w) (by omega)
  have hv : i ∈ window n w j := mem_window.2 (by omega)
  rcases mem_union.1 hj with hj | hj
  · exact mem_union_left _ ((mem_lost _).2 ⟨j, hj, hv⟩)
  · exact mem_union_right _ ((mem_lost _).2 ⟨j, hj, hv⟩)

/-- In a pair of erasure patterns only the ends need be charged in
the coherent-information bound. -/
theorem commonBound (n : ℕ) (hw : 0 < w) (hp : p ≤ 1) (h : 1 ≤ (w + 1 : ℝ) * p) :
    CommonBound (lost (window n w)) (faultWeight (fun _ => p)) (2 * ((w - 1 : ℕ) : ℝ)) := by
  intro f L hL hf
  let g := f ∘ lost (window n w)
  have ht := RunCover.sum_le hw hp h g g (L := 2 * (2 * ((w - 1 : ℕ) : ℝ) * L))
    fun A C hAC => by
      refine (hf (lost (window n w) A) (lost (window n w) C)).trans ?_
      rw [← mul_assoc 2 (2 * ((w - 1 : ℕ) : ℝ))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
        exact_mod_cast common_survivors_le hw hAC) (by norm_num)) hL
  rw [← two_mul] at ht
  exact le_of_mul_le_mul_left ht (by norm_num)

/-- **Zero quantum capacity above and at the covering threshold.** -/
theorem capacity_zero (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : 1 ≤ (w + 1 : ℝ) * p) :
    IsGreatest {R : ℝ | Achievable (fun n => lost (window n w))
      (fun _ => faultWeight (fun _ => p)) R} 0 := by
  have hw₀ (n) (A : Finset (Fin (n + 1 - w))) : 0 ≤ faultWeight (fun _ => p) A :=
    faultWeight_nonneg (fun _ => hp) (fun _ => hp') A
  constructor
  · intro ε hε
    exact Eventually.of_forall fun n => ⟨1, by decide, by simpa using hε.le,
      CanTransmit.one _ (hw₀ n) (sum_faultWeight _) hε.le⟩
  · intro R hR
    exact Achievable.le_of_commonBound hR hw₀ (fun _ => sum_faultWeight _)
      (b := fun _ => 2 * ((w - 1 : ℕ) : ℝ))
      (Eventually.of_forall fun n => commonBound n hw hp' h)
      (tendsto_const_div_atTop_nhds_zero_nat _)

end HazardLoss.Line
