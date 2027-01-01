/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.ReadMoment
import FTQCLean.FT.Erasure.Capacity.RandomFidelity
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

/-- Logical qubits left after subtracting the mean number of logical
Pauli bits available to the erasure environment. -/
noncomputable def netLogical (S : StabCode ι) (w : Ω → ℝ) : ℝ :=
  S.numLogical - meanLogical loss S w

omit [DecidableEq ι] in
theorem netLogical_le (S : StabCode ι) (hw : ∀ a, 0 ≤ w a) :
    netLogical loss S w ≤ S.numLogical :=
  sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (hw a) (Nat.cast_nonneg _))

/-- An outer code on any initial logical register attains the entire family of exponential
bounds on its error. Choose the parameter after choosing the code. -/
theorem exists_refinement_error_le_moment (T : StabCode ι) {k : ℕ} (hk : k ≤ T.numLogical)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∃ (S : StabCode ι) (_ : T ≤ S) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k))) (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ ∀ t : ℝ, 0 ≤ t → t ≤ log 2 →
        1 - fidelity loss w (KrausFamily.single U.toMatrix) D ≤
          exp (t * (k - (T.numLogical : ℝ))) *
          ∑ a, w a * exp (t * T.logicalCount (loss a)) := by
  obtain ⟨S, hT, hkS, U, D, hd, hf⟩ := exists_refinement_fidelity_ge loss T hk hw
  refine ⟨S, hT, hkS, U, D, hd, fun t ht ht' => ?_⟩
  refine (sub_le_sub_left hf 1).trans ?_
  rw [← hs, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_left (refinement_error_le_exp T hk (loss a) ht ht') (hw a)
  rw [mul_sub, mul_one] at h
  simpa only [one_mul, mul_left_comm (exp _) (w a), ← exp_add,
    show t * (k - (T.numLogical : ℝ)) + t * T.logicalCount (loss a) =
      t * (T.logicalCount (loss a) + k - (T.numLogical : ℝ)) by ring] using h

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
  obtain ⟨S, _, hkS, U, D, hd, hf⟩ := exists_refinement_error_le_moment loss
    (⊥ : StabCode ι) (k := k) (by simpa [StabCode.numLogical]) hw hs
  refine ⟨S, hkS, U, D, hd, fun t ht ht' => ?_⟩
  simpa only [StabCode.numLogical, StabCode.rank_bot, Nat.sub_zero, StabCode.logicalCount_bot,
    Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc t (2 : ℝ), mul_comm t (2 : ℝ)] using hf t ht ht'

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

/-- Starting from any inner stabilizer, one can protect all but the
mean leakage plus a margin L. The refined code preserves every signed
check. No disjoint coupling of the losses is needed. -/
theorem exists_refinement_le_exp (T : StabCode ι) (hm : Monotone loss)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    {k : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hgap : (k : ℝ) + L ≤ netLogical loss T (faultWeight p)) :
    ∃ (S : StabCode ι) (_ : T ≤ S) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k))) (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ 1 - fidelity loss (faultWeight p) (KrausFamily.single U.toMatrix) D ≤
        exp (-(4 * L ^ 2) / (9 * ∑ i, b i)) := by
  have hk := hgap.trans (netLogical_le loss T (faultWeight_nonneg hp hp'))
  have hkn : (k : ℝ) ≤ T.numLogical := by linarith only [hk, hL]
  have hn : (T.numLogical : ℝ) ≤ Fintype.card ι :=
    Nat.cast_le.2 (Nat.sub_le _ _)
  obtain ⟨S, hT, hkS, U, D, hd, hf⟩ := exists_refinement_error_le_moment loss T
    (Nat.cast_le.1 hkn) (faultWeight_nonneg hp hp') (sum_faultWeight p)
  have hl : L ≤ ∑ i, b i := by linarith only [Nat.cast_nonneg (α := ℝ) k, hk, hn, h.card_le_sum]
  refine ⟨S, hT, hkS, U, D, hd, optimize hL hl ?_⟩
  intro t ht ht'
  refine (hf t ht ht').trans ?_
  refine (mul_le_mul_of_nonneg_left (h.logical_moment_le T hm hp hp' t)
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  unfold netLogical at hgap
  linarith only [mul_le_mul_of_nonneg_left hgap ht]

/-- The matching lower-tail estimate for any stabilizer and any
decoder, without a disjoint pairing. -/
theorem fidelity_le_of_mean {K : Type} [Fintype K] [DecidableEq K]
    {S : StabCode ι} (hm : Monotone loss)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hn : L ≤ Fintype.card ι)
    (hl : L ≤ meanLogical loss S (faultWeight p))
    (U : Encoder S.codeSpace K) {D : KrausFamily (ι → Option F2) K} (hd : D.IsTP) :
    fidelity loss (faultWeight p) (KrausFamily.single U.toMatrix) D ≤
      exp (-(4 * L ^ 2) / (9 * ∑ i, b i)) := by
  refine optimize hL (hn.trans h.card_le_sum) fun t ht ht' => ?_
  refine (fidelity_le loss (faultWeight_nonneg hp hp') U hd).trans ?_
  refine (inverseClasses_le_laplace loss S (faultWeight_nonneg hp hp') ht').trans ?_
  refine (h.logical_moment_le S hm hp hp' (-t)).trans (exp_le_exp.2 ?_)
  rw [neg_sq]
  linarith only [mul_le_mul_of_nonneg_left hl ht]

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
