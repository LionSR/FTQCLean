/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.RecoveryConverse

/-!
# Two finite separations for checks of weight at most six

At erasure probability one fifth local recovery already excludes rate
one half. At one third, the loss classes and local recovery together
exclude rate three tenths. All comparisons use exact rationals.
-/

open Finset Real Capacity

namespace GroupLoss

private theorem binom_two (z : ℝ) : binomialExcess 3 2 z = z ^ 3 ∧
    binomialExcess 4 2 z = 4 * z ^ 3 * (1 - z) + 2 * z ^ 4 ∧
    binomialExcess 5 2 z = 10 * z ^ 3 * (1 - z) ^ 2 + 10 * z ^ 4 * (1 - z) + 3 * z ^ 5 := by
  norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
  constructor <;> ring

private theorem fifth_values :
    recoverySlope (1 / 5) 6 2 3 = 67493617031686 / 95367431640625 ∧
    recoveryCeiling (1 / 5) 6 2 3 1 = 16311922465734 / 33746808515843 := by
  simp only [recoveryCeiling, recoverySlope, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two _).1, (binom_two _).2.1]
  norm_num [recoveryGain]

private theorem third_values :
    recoverySlope (1 / 3) 6 2 4 = 88773333544 / 94143178827 ∧
    recoveryCeiling (1 / 3) 6 2 4 1 = 39917930225 / 133160000316 := by
  simp only [recoveryCeiling, recoverySlope, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two _).2.1, (binom_two _).2.2]
  norm_num [recoveryGain]

/-- At p = 1/5, both the base comparison and a nonzero tangent
separate from the bounded-check Delfosse–Zémor ceiling. -/
theorem weightSix_separation :
    recoveryCeiling (1 / 5) 6 2 3 1 < 4834 / 10000 ∧
      recoveryBase (1 / 5) 6 = 606 / 1231 ∧ 5021 / 10000 < delfosseZemor (1 / 5) 6 := by
  rw [fifth_values.2]
  norm_num [recoveryBase, delfosseZemor]

/-- At p = 1/3 the fourth line needs both corrections to cross 3/10. -/
theorem weightSix_third_separation :
    recoveryCeiling (1 / 3) 6 2 4 1 < 3 / 10 ∧
      3 / 10 < recoveryBase (1 / 3) 6 ∧ 3 / 10 < rateCeiling (1 / 3) 6 2 4 1 := by
  rw [third_values.2]
  simp only [rateCeiling, lineCeiling, lineSlope, binomialExcess.slope,
    (binom_two _).2.1, (binom_two _).2.2]
  norm_num [recoveryBase]

variable {ι k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]
    {S : StabCode ι} {M : κ → Pauli ι}

private theorem weightSix_converse (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    {p R c : ℝ} {t : ℕ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hR : R * Fintype.card ι ≤ S.numLogical) (h : recoveryCeiling p 6 2 t 1 < R)
    (hc : 1 / c ≤ (recoverySlope p 6 2 t * (R - recoveryCeiling p 6 2 t 1)) ^ 2 / (32 * p))
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / c) := by
  refine (entFidelity_iid_le_of_recoveryRate (t := t) hM hp hp' (by decide) hw
    (sub_nonneg.mpr h.le) (by simpa only [add_sub_cancel] using hR) U hD).trans (exp_le_exp.mpr ?_)
  rw [neg_div, neg_div, neg_le_neg_iff, mul_div_assoc, div_eq_mul_one_div _ c]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

/-- Erasure probability 1/5, coding rate at least 1/2. -/
theorem entFidelity_iid_weightSix (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 5)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 46200) := by
  have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
  refine weightSix_converse (t := 3) (R := 1 / 2) hM hw (by norm_num) (by norm_num)
    (by linarith only [hc]) (by linarith only [weightSix_separation.1]) ?_ U hD
  rw [fifth_values.1, fifth_values.2]
  norm_num

/-- Erasure probability 1/3, coding rate at least 3/10. -/
theorem entFidelity_iid_weightSix_third (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    (hR : 3 * Fintype.card ι ≤ 10 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 3)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 236000000) := by
  have hc : 3 * (Fintype.card ι : ℝ) ≤ 10 * S.numLogical := by exact_mod_cast hR
  refine weightSix_converse hM hw (by norm_num) (by norm_num)
    (by linarith only [hc]) weightSix_third_separation.1 ?_ U hD
  rw [third_values.1, third_values.2]
  norm_num

end GroupLoss
