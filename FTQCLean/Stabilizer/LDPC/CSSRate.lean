/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import FTQCLean.Stabilizer.LDPC.GrowingRate

/-!
# Rate bounds for CSS parity-check matrices

Only the row weights are needed. For the generalization to mixed Pauli
generators see CheckWeight.limsup_growing and CheckWeight.limsup_labels.
-/

open Filter CheckWeight
open scoped Matrix

namespace CSSCode

variable {ι ρX ρZ : Type*} [Fintype ι] {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2}
  {w t d : ℕ}

theorem checkGenerators_weight_le (hx : HX.RowWeightLe w) (hz : HZ.RowWeightLe w) :
    ∀ j, (checkGenerators HX HZ j).weight ≤ w := by
  rintro (i | j)
  · rw [checkGenerators_inl, GenPauli.weight_ofX]
    exact hx i
  rw [checkGenerators_inr, GenPauli.weight_ofZ]
  exact hz j

@[simp] theorem threeSites_checkGenerators (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) :
    threeSites (checkGenerators HX HZ) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨j | j, hj⟩ := mem_threeSites.1 hi (1, 1) (by decide)
  · exact zero_ne_one (α := F2) (congrArg Prod.snd hj)
  exact zero_ne_one (α := F2) (congrArg Prod.fst hj)

/-- **Finite weight-four CSS bound**, without column-weight factors.
Compare Hsieh, Li and Lin, *Simplified Quantum Weight Reduction with
Optimal Bounds*, Theorem 7.2 and Appendix A. -/
theorem ofCheck_weight_four [Fintype ρX] [Fintype ρZ] (h : HX * HZᵀ = 0)
    (hx : HX.RowWeightLe 4) (hz : HZ.RowWeightLe 4)
    (hd : (ofCheck HX HZ h).toStabCode.DistGE d) (hl : 3 ^ t < d) :
    (4 * t + 8) * (ofCheck HX HZ h).toStabCode.numLogical ≤ 10 * Fintype.card ι := by
  simpa using weight_four (ofCheck_isGeneratedBy _ _ h) (checkGenerators_weight_le hx hz) hd hl

section Family

variable {ι ρX ρZ : ℕ → Type*} [∀ i, Fintype (ι i)] [∀ i, Fintype (ρX i)]
  [∀ i, Fintype (ρZ i)] {HX : ∀ i, Matrix (ρX i) (ι i) F2} {HZ : ∀ i, Matrix (ρZ i) (ι i) F2}
  {d : ℕ → ℕ} (h : ∀ i, HX i * (HZ i)ᵀ = 0)
  (hx : ∀ i, (HX i).RowWeightLe w) (hz : ∀ i, (HZ i).RowWeightLe w)
  (hd : ∀ i, (ofCheck (HX i) (HZ i) (h i)).toStabCode.DistGE (d i))

include hx hz hd

/-- The growing-distance CSS ceiling announced as Corollary 2 of
G. Mergen, *The Rate Cost of Low-Weight Checks in CSS Quantum LDPC Codes*. -/
theorem ofCheck_limsup_growing (hw : 4 ≤ w) (h' : Tendsto d atTop atTop) :
    limsup (fun i => ((ofCheck (HX i) (HZ i) (h i)).toStabCode.numLogical : ℝ) /
      Fintype.card (ι i)) atTop ≤ ((w : ℝ) - 4) / w := by
  simpa using limsup_growing hw (fun i => ofCheck_isGeneratedBy _ _ (h i))
    (fun i => checkGenerators_weight_le (hx i) (hz i)) hd h'

/-- The superlogarithmic-distance CSS ceiling announced as Theorem 5
of the same manuscript. -/
theorem ofCheck_limsup_superlog (hw : 4 ≤ w)
    (h' : Tendsto (fun i => (d i : ℝ) / Real.log ((Fintype.card (ι i) : ℝ) + 2)) atTop atTop) :
    limsup (fun i => ((ofCheck (HX i) (HZ i) (h i)).toStabCode.numLogical : ℝ) /
      Fintype.card (ι i)) atTop ≤ ((w : ℝ) - 4) * (w - 2 : ℝ) / ((w : ℝ) ^ 2 + 2) := by
  simpa [labelCeiling] using limsup_labels_of_eventually hw
    (fun i => ofCheck_isGeneratedBy _ _ (h i))
    (fun i => checkGenerators_weight_le (hx i) (hz i)) hd h' (le_refl 0) (by simp)

end Family

end CSSCode
