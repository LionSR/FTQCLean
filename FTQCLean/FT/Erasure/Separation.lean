/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.StrongConverse

/-!
# Weight six at erasure rate one fifth

The singleton loss-class estimate excludes rate one half where the surviving-generator
bound alone does not. All arithmetic here uses exact rationals.
-/

open Finset Real Capacity

namespace GroupLoss

private theorem weightSix_values :
    rateSlope (1 / 5) 6 2 3 = 347684279653109 / 476837158203125 ∧
    rateCeiling (1 / 5) 6 2 3 1 = 172134273246867 / 347684279653109 := by
  have h (z : ℝ) : binomialExcess 3 2 z = z ^ 3 ∧
      binomialExcess 4 2 z = 4 * z ^ 3 * (1 - z) + 2 * z ^ 4 := by
    norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
    ring
  simp only [rateCeiling, rateSlope, lineCeiling, lineSlope, binomialExcess.slope,
    (h _).1, (h _).2]
  norm_num

/-- Exact separation. The improved ceiling is below `0.4951`, while the
Delfosse–Zémor ceiling is above `0.5021`. -/
theorem weightSix_separation :
    rateCeiling (1 / 5) 6 2 3 1 < 4951 / 10000 ∧
      5021 / 10000 < delfosseZemor (1 / 5) 6 := by
  rw [weightSix_values.2]
  norm_num [delfosseZemor]

/-- At erasure probability `1/5`, **every** stabilizer of rate at least `1/2` generated
by checks of weight at most six has exponentially small entanglement fidelity. -/
theorem entFidelity_iid_weightSix {ι k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 5)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 125000) := by
  let ε := 1 / 2 - rateCeiling (1 / 5) 6 2 3 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightSix_separation.1]
  have hg : (rateCeiling (1 / 5) 6 2 3 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_rate hM (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num) hw hε hg U hD).trans (exp_le_exp.mpr ?_)
  unfold ε
  rw [weightSix_values.1, weightSix_values.2]
  rw [neg_div, neg_div, neg_le_neg_iff, mul_div_assoc, div_eq_mul_one_div _ 125000]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

end GroupLoss
