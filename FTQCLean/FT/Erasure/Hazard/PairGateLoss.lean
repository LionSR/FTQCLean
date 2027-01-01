/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Hazard.Converse

/-!
# Two pair-loss opportunities per atom

Every site is touched by two pair triggers. Each fires independently
with probability 1/8 and removes both sites. Physical loss has marginal
probability 15/64. The mean-loss ceiling is 17/32, yet weight six already
forces exponentially small fidelity at rate one half. The pair graph can
be any collection of cycles, including parallel edges.
-/

open Finset Real GroupLoss

namespace HazardLoss

/-- The profile improves on counting directly surviving checks even
though each trigger can affect four local Pauli bits. -/
theorem pair_separation :
    ceiling (1 / 8) (15 / 64) (128 / 343) 12 4 6 1 < 463 / 1000 ∧
      463 / 1000 < ceiling (1 / 8) (15 / 64) (128 / 343) 12 4 0 1 := by
  norm_num [ceiling, lineCeiling, lineSlope, binomialExcess.slope,
    binomialExcess.eq_sum, sum_range_succ, Nat.choose]

set_option maxRecDepth 4096 in
/-- **Overlapping pair losses.** For every quantum decoder, at least
one logical qubit per two atoms and check weight at most six imply
exponential suppression of entanglement fidelity. -/
theorem fidelity_le_pair_weightSix {ι β k : Type} {κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype k] [DecidableEq k]
    (H : β → Finset ι) {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    (hB : ∀ j, (H j).card = 2) (hd : ∀ i, (incident H i).card = 2)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    PatternLoss.fidelity (lost H) (faultWeight (fun _ => 1 / 8))
      (KrausFamily.single U.toMatrix) D ≤ exp (-(Fintype.card ι : ℝ) / 3874) := by
  let ε := 1 / 2 - ceiling (1 / 8) (15 / 64) (128 / 343) 12 4 6 1
  have he : 0 ≤ ε := sub_nonneg.2 (pair_separation.1.le.trans (by norm_num))
  have h : (ceiling (1 / 8) (15 / 64) (128 / 343) 12 4 6 1 + ε) * Fintype.card ι ≤
      S.numLogical := by
    have h' : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    rw [add_sub_cancel]
    linarith only [h']
  have hq := fidelity_le_regular (d := 1) (t := 6) H hM hw hB (by decide) hd
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (by norm_num [conditional]) he
    (by norm_num [conditional]; exact h) U hD
  refine hq.trans (exp_le_exp.2 ?_)
  rw [neg_div, neg_div, neg_le_neg_iff, mul_div_assoc, div_eq_mul_one_div _ 3874]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  norm_num [ε, conditional, ceiling, lineCeiling, lineSlope, binomialExcess.slope,
    binomialExcess.eq_sum, sum_range_succ, Nat.choose]

end HazardLoss
