/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.ProjectionRank

/-!
# Leakage through the local commutation code

Local recovery makes the thinning comparison strict. The kernel contributes
at the usual linear rate. If a single loss group already carries a logical
operator, count its possible contribution once more in the leakage. This
allows arbitrary encoders without a minimum distance condition.
-/

open Finset Module Submodule

namespace GroupLoss

/-- Fraction of the mean surviving commutation rank certified as excess
over the mean erased rank. -/
noncomputable def recoveryGain (p : ℝ) (w : ℕ) : ℝ :=
  let t := p / (1 - p)
  1 - t * (1 - (1 - t) ^ (w - 1))

variable {ι β κ : Type*} [Fintype ι] [DecidableEq β]
  (b : ι → β) (S : StabCode ι) (g : κ → Symp ι F2)

/-- A single correctable loss group has no logical radical directions. -/
noncomputable def lossFactor : ℕ := by
  classical
  exact if ∀ j, S.CorrectsErasure (Fintype.preimage b {j}) then 1 else 2

@[simp] theorem lossFactor_eq_one (hc : ∀ j, S.CorrectsErasure (Fintype.preimage b {j})) :
    lossFactor b S = 1 := by simp [lossFactor, hc]

theorem lossFactor_bounds : 1 ≤ lossFactor b S ∧ lossFactor b S ≤ 2 := by
  unfold lossFactor
  split <;> omega

variable [DecidableEq ι] [Fintype β] [Fintype κ]

private theorem pointwise_leakage (he : span F2 (Set.range g) = S.hat)
    (hg : ∀ k, g k ∈ S.hat) (E : Finset β) :
    2 * (Fintype.preimage b E).card + commDim b S g Eᶜ + finrank F2 (hidden b S g) ≤
      S.rank + commDim b S g E + 2 * hiddenDim b S g E +
        lossFactor b S * S.logicalCount (Fintype.preimage b E) := by
  have h₁ := S.logicalCount_add_rank_add_stabilizerCount (Fintype.preimage b E)
  have h₂ := stabilizerCount_le_comm_add_hidden b S g E
  have h₃ := comm_add_hidden_le_survivors b S g he E
  unfold lossFactor
  split
  · rename_i hc
    have h : radicals b S E ≤ hidden b S g ⊓ Symp.supported (Fintype.preimage b E : Set ι) :=
      le_inf ((show radicals b S E ≤ radicals b S univ from
        Finset.sup_le_iff.2 fun j _ => Finset.le_sup (mem_univ j)).trans
          (radicals_le_hidden b S g hg hc)) (radicals_supported b S E)
    have hr : (∑ j ∈ E, finrank F2 (radical b S j)) ≤ hiddenDim b S g E := by
      rw [← finrank_radicals, hiddenDim, hidden_part]
      exact Submodule.finrank_mono h
    omega
  have := radicals_le_logical_add_hidden b S g hg E
  omega

/-- **Enhanced rank comparison.** The shortened commutation code contributes
a larger fraction than a general supermodular set function. -/
theorem meanLogical_ge_comm (he : span F2 (Set.range g) = S.hat)
    {w : ℕ} (hw : ∀ k, (blocks b (g k)).card ≤ w) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    2 * p * Fintype.card ι - S.rank +
      recoveryGain p w * LinearCode.meanPart Prod.fst (commCode b g S) (1 - p) +
      (1 - 2 * p) * finrank F2 (hidden b S g) ≤
        lossFactor b S * meanLogical b S (fun _ => p) := by
  let r := fun _ : β => p
  have hg (k) : g k ∈ S.hat := by rw [← he]; exact subset_span (Set.mem_range_self _)
  have hp₁ : p ≤ 1 := by linarith
  have h (E : Finset β) : 2 * ((Fintype.preimage b E).card : ℝ) + commDim b S g Eᶜ +
      (finrank F2 (hidden b S g) : ℝ) ≤
      S.rank + (commDim b S g E : ℝ) + 2 * (hiddenDim b S g E : ℝ) +
        (lossFactor b S : ℝ) * S.logicalCount (Fintype.preimage b E) := by
    exact_mod_cast pointwise_leakage b S g he hg E
  have hsum := sum_le_sum (s := univ) fun E _ => mul_le_mul_of_nonneg_left
    (h E) (faultWeight_nonneg (fun _ => hp) (fun _ => hp₁) E)
  have hc := expected_card b r
  rw [sum_const, card_univ, nsmul_eq_mul] at hc
  have hN := LinearCode.sum_finrank_flagPart_le (Sum.elim b b) (hidden b S g) hp hp₁
  have ht : 0 ≤ p / (1 - p) := div_nonneg hp (by linarith)
  have ht' : p / (1 - p) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hf := (commCode_recovery b g S hg hw).compare ht ht' (show 0 ≤ 1 - p by linarith)
    (by linarith)
  rw [mul_div_cancel₀ p (by linarith : 1 - p ≠ 0)] at hf
  have hB := sum_faultWeight_compl r (fun E => (commDim b S g E : ℝ))
  simp only [mul_add, sum_add_distrib, mul_left_comm (faultWeight _ _) (2 : ℝ),
    mul_left_comm (faultWeight _ _) (lossFactor b S : ℝ), ← mul_sum] at hsum
  rw [← sum_mul, ← sum_mul, sum_faultWeight] at hsum
  unfold meanLogical recoveryGain LinearCode.meanPart
  simp only [LinearCode.meanPart] at hf
  dsimp only [r, commDim, hiddenDim] at hB hc hsum
  linarith only [hsum, hN, hf, hB, hc]

end GroupLoss
