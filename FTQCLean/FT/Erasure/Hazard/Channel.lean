/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Hazard.Coupling
import FTQCLean.FT.Erasure.Capacity.PatternConverse

/-!
# A finite stabilizer strong converse for overlapping hazards

For arbitrary rates satisfying the local product condition,
the rate ceiling is one minus twice the mean fraction of lost sites.
The cost in the exponent adds the squares of the trigger sizes, weighted
by their individual probabilities. A site may belong to several triggers.
-/

open Finset Real PatternLoss

namespace HazardLoss

variable {ι β : Type*} [DecidableEq ι] (H : β → Finset ι)

/-- One more trigger can add at most its footprint to the union. -/
theorem bounded [DecidableEq β] : Bounded (lost H) (fun j => (H j).card) where
  empty := lost_empty H
  mono := lost_mono H
  step j E := by rw [lost_insert]; exact card_union_le _ _

variable [Fintype ι] [Fintype β]

theorem sum_card : ∑ j, ((H j).card : ℝ) = ∑ i, ((incident H i).card : ℝ) := by
  have h (i : ι) : ((incident H i).card : ℝ) =
      ∑ j, if i ∈ H j then (1 : ℝ) else 0 := (sum_boole _ _).symm
  simp_rw [h]
  rw [sum_comm]
  simp

theorem cost_le {p : ℝ} (hp : 0 ≤ p) {B r : ℕ}
    (hB : ∀ j, (H j).card ≤ B) (hr : ∀ i, (incident H i).card ≤ r) :
    cost (fun j => (H j).card) (fun _ => p) ≤ p * B * r * Fintype.card ι := by
  calc
    _ ≤ ∑ j, p * B * ((H j).card : ℝ) := by
      refine sum_le_sum fun j _ => ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 (hB j)) hp) (Nat.cast_nonneg _)
    _ ≤ p * B * ∑ _ : ι, (r : ℝ) := by
      rw [← mul_sum, sum_card]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => Nat.cast_le.2 (hr i))
        (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

section Channel

variable {ι β k : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype k] [DecidableEq k] {H : β → Finset ι} {S : StabCode ι}

/-- **Exponential converse.** For arbitrary stabilizer codes, any
positive gap above the mean-loss ceiling costs entanglement fidelity.
No sparsity assumption is needed. -/
theorem fidelity_le_exp {p : β → ℝ} (h : Admissible H p)
    {L : ℝ} (hL : 0 ≤ L)
    (hgap : L ≤ S.numLogical - (Fintype.card ι : ℝ) + 2 * ∑ i, rate H p i)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity (lost H) (faultWeight p) (KrausFamily.single U.toMatrix) D ≤
      exp (-(L ^ 2) / (8 * cost (fun j => (H j).card) p)) := by
  obtain ⟨Q⟩ := h.paired
  have hc := meanLogical_ge (lost H) S (sum_faultWeight p) Q.marginalLE_one
  rw [expected_card, sub_self, zero_mul, add_zero] at hc
  exact (bounded H).fidelity_le_exp h.nonneg h.le_one U hD hL (hgap.trans hc)

end Channel

end HazardLoss
