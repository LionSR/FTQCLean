/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.ReadMoment
import FTQCLean.FT.Erasure.RandomFidelity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite coding bounds in terms of the physical flag marginals

Below one minus twice the average loss rate there are stabilizer codes of
exponentially small error if the total read weight grows linearly. Above
the same rate, monotonicity and a disjoint pairing suffice for exponentially
small fidelity for every stabilizer code, regardless of the decoder.

The laws may vary with the block length, and the number and incidence
degrees of hidden triggers can be arbitrarily large.
-/

open Real Finset

namespace PatternLoss

private theorem optimize {y L A : ℝ} (hL : 0 ≤ L) (hA : L ≤ A)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ log 2 → y ≤ exp (-t * L + t ^ 2 / 2 * A)) :
    y ≤ exp (-(4 * L ^ 2) / (9 * A)) := by
  have hl : (2 : ℝ) / 3 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  rcases (hL.trans hA).eq_or_lt with hz | ha
  · simpa [← hz] using h 0 le_rfl (by linarith)
  let t := 2 * L / (3 * A)
  have ht : t ≤ 2 / 3 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (h t (by unfold t; positivity) (ht.trans hl)).trans_eq ?_
  congr 1
  unfold t
  field_simp
  ring

section Direct

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  (loss : Ω → Finset ι) {w : Ω → ℝ}

/-- A single stabilizer code attains the entire family of exponential
bounds on its error. Choose the parameter after choosing the code. -/
theorem exists_error_le_moment {k : ℕ} (hk : k ≤ Fintype.card ι)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∃ (S : StabCode ι) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k))) (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ ∀ t : ℝ, 0 ≤ t → t ≤ log 2 →
        1 - fidelity loss w (KrausFamily.single U.toMatrix) D ≤
          exp (t * (k - (Fintype.card ι : ℝ))) *
          ∑ a, w a * exp ((2 * t) * (loss a).card) := by
  obtain ⟨S, hkS, U, D, hd, hf⟩ := exists_fidelity_ge loss hk hw
  refine ⟨S, hkS, U, D, hd, fun t ht ht' => ?_⟩
  refine (sub_le_sub_left hf 1).trans ?_
  rw [← hs, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_left (error_le_exp hk (loss a).card ht ht') (hw a)
  rw [mul_sub, mul_one] at h
  simpa only [one_mul, mul_left_comm (exp _) (w a), ← exp_add,
    show t * (k - (Fintype.card ι : ℝ)) + 2 * t * (loss a).card =
      t * (2 * (loss a).card + k - (Fintype.card ι : ℝ)) by ring] using h

end Direct

namespace Reads

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  {loss : Finset β → Finset ι} {H : β → Finset ι} {b : ι → ℝ}
  (h : Reads loss H b) {p : β → ℝ}

include h

/-- **Achievability.** For a nonnegative margin L below the mean-loss
threshold, the optimal error is at most exp(−4L²/(9∑b)). No assumption
on pairing or monotonicity is required. -/
theorem exists_error_le_exp (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {L : ℝ} (hL : 0 ≤ L)
    (hgap : L ≤ (Fintype.card ι : ℝ) - k - 2 * ∑ A, faultWeight p A * (loss A).card) :
    ∃ (S : StabCode ι) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k))) (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ 1 - fidelity loss (faultWeight p) (KrausFamily.single U.toMatrix) D ≤
        exp (-(4 * L ^ 2) / (9 * ∑ i, b i)) := by
  obtain ⟨S, hkS, U, D, hd, hf⟩ := exists_error_le_moment loss hk
    (faultWeight_nonneg hp hp') (sum_faultWeight p)
  have hμ : 0 ≤ ∑ A, faultWeight p A * (loss A).card :=
    sum_nonneg fun A _ => mul_nonneg (faultWeight_nonneg hp hp' A) (Nat.cast_nonneg _)
  refine ⟨S, hkS, U, D, hd, optimize hL (by linarith [h.card_le_sum]) ?_⟩
  intro t ht ht'
  refine (hf t ht ht').trans ?_
  refine (mul_le_mul_of_nonneg_left (h.card_moment_le hp hp' (2 * t))
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hgap ht]

/-- **Stabilizer converse.** Under a disjoint pairing, any positive
lower bound on mean leakage gives a variance-sensitive exponent. -/
theorem fidelity_le_exp {K : Type} [Fintype K] [DecidableEq K]
    {S : StabCode ι} (hm : Monotone loss)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (Q : ErasurePairing loss (faultWeight p))
    {L : ℝ} (hL : 0 ≤ L) (hl : L ≤ meanLogical loss S (faultWeight p))
    (U : Encoder S.codeSpace K) {D : KrausFamily (ι → Option F2) K} (hd : D.IsTP) :
    fidelity loss (faultWeight p) (KrausFamily.single U.toMatrix) D ≤
      exp (-(L ^ 2) / (9 * readVariance b (siteRate loss (faultWeight p)))) := by
  have hu : meanLogical loss S (faultWeight p) ≤
      2 * ∑ A, faultWeight p A * (loss A).card := by
    rw [mul_sum]
    refine sum_le_sum fun A _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast S.logicalCount_le (loss A))
      (faultWeight_nonneg hp hp' A)
  refine (optimize hL (hl.trans (hu.trans (h.twice_expected_card_le hp hp' Q))) ?_).trans_eq ?_
  · intro t ht ht'
    refine (fidelity_le loss (faultWeight_nonneg hp hp') U hd).trans ?_
    refine (h.inverseClasses_le_variance S hm hp hp' Q ht ht').trans (exp_le_exp.2 ?_)
    linarith only [mul_le_mul_of_nonneg_left hl ht]
  · congr 1
    rw [neg_div, neg_div, mul_left_comm (9 : ℝ) 4, mul_div_mul_left _ _ (by norm_num)]

end Reads

end PatternLoss
