/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.PatternChannel
import FTQCLean.FT.Erasure.Pattern.Moment

/-!
# Finite stabilizer converse for bounded erasure triggers
-/

open Finset Real

namespace PatternLoss.Bounded

variable {ι β k : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype k] [DecidableEq k] {loss : Finset β → Finset ι} {b : β → ℕ}
  {S : StabCode ι} (h : Bounded loss b)

include h

/-- Mean logical Pauli leakage lower bounds apply to every decoder. -/
theorem fidelity_le_exp {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP)
    {L : ℝ} (hL : 0 ≤ L) (hl : L ≤ meanLogical loss S (faultWeight r)) :
    fidelity loss (faultWeight r) (KrausFamily.single U.toMatrix) D ≤
      exp (-(L ^ 2) / (8 * cost b r)) :=
  (fidelity_le loss (faultWeight_nonneg hr hr') U hD).trans (h.inverseClasses_le_exp S hr hr' hL hl)

/-- When cost and leakage are extensive, any positive lower bound δ on
leakage per physical site yields an exponential fidelity upper bound. -/
theorem fidelity_le_of_density {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP)
    {v : ℝ} (hv : cost b r ≤ v * Fintype.card ι)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl : δ * Fintype.card ι ≤ meanLogical loss S (faultWeight r)) :
    fidelity loss (faultWeight r) (KrausFamily.single U.toMatrix) D ≤
      exp (-(Fintype.card ι * δ ^ 2) / (8 * v)) := by
  refine (h.fidelity_le_exp hr hr' U hD (by positivity) hl).trans (exp_le_exp.mpr ?_)
  have hm := hl.trans (h.meanLogical_le_cost S hr hr')
  rcases hδ.eq_or_lt with h₀ | h₀
  · simp [← h₀]
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with hn | hn
  · simp [← hn]
  have hpos : 0 < cost b r := by linarith only [hm, mul_pos h₀ hn]
  rw [neg_div, neg_div, neg_le_neg_iff]
  calc
    _ = (δ * Fintype.card ι) ^ 2 / (8 * (v * Fintype.card ι)) := by
      rw [← mul_assoc (8 : ℝ),
        show (δ * Fintype.card ι) ^ 2 = Fintype.card ι * δ ^ 2 * Fintype.card ι by ring,
        mul_div_mul_right _ _ hn.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)

end PatternLoss.Bounded
