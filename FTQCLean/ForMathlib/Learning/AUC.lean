/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Monotone.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The area under the ROC curve is the Mann–Whitney statistic

A scoring classifier assigns scores `s⁺ᵢ` to `m` positive and `s⁻ⱼ` to `k` negative examples.
Its **AUC** is the fraction of (positive, negative) pairs ranked correctly, ties counting `1/2`:
`AUC = (1 / m k) ∑ᵢ ∑ⱼ κ(s⁺ᵢ, s⁻ⱼ)` with `κ(a, b) = [a > b] + ½ [a = b]`.

* `AUC.auc_mem`: `0 ≤ AUC ≤ 1`; `AUC.auc_eq_one_iff`: `AUC = 1` iff every positive outscores
  every negative.
* `AUC.auc_neg`: reversing the scores gives `1 - AUC`.
* `AUC.auc_comp`: AUC depends only on the ranking: it is invariant under strictly increasing
  transformations of the scores.
* `AUC.auc_eq_mean_tpr` (**the ROC area**): `AUC = (1/k) ∑ⱼ TPR(s⁻ⱼ)`, where `TPR(t)` is the
  (tie-corrected) true-positive rate at threshold `t`: sweeping the threshold, the ROC curve
  steps right by `1/k` at each negative, at height `TPR`.
* `AUC.rankSum` (**Mann–Whitney**): with distinct positive scores, the sum of the positives'
  ranks in the pooled sample is `m (m + 1) / 2 + U`, where `U` counts the pairs with
  `s⁻ⱼ < s⁺ᵢ`.

## References

* H. B. Mann, D. R. Whitney, *On a test of whether one of two random variables is
  stochastically larger than the other*, Ann. Math. Statist. 18 (1947), 50–60.
* D. J. Hand, R. J. Till, *A simple generalisation of the area under the ROC curve for multiple
  class classification problems*, Mach. Learn. 45 (2001), 171–186.
-/

open Finset

namespace AUC

/-- The pairwise kernel: `1` for a correct ranking, `1/2` for a tie. -/
noncomputable def κ (a b : ℝ) : ℝ := if b < a then 1 else if a = b then 1 / 2 else 0

theorem κ_mem (a b : ℝ) : 0 ≤ κ a b ∧ κ a b ≤ 1 := by
  unfold κ; split_ifs <;> norm_num

theorem κ_neg (a b : ℝ) : κ (-a) (-b) = 1 - κ a b := by
  unfold κ
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, h.not_gt, h.ne]
  · norm_num
  · simp [h, h.not_gt, h.ne']

theorem κ_comp {g : ℝ → ℝ} (hg : StrictMono g) (a b : ℝ) : κ (g a) (g b) = κ a b := by
  simp only [κ, hg.lt_iff_lt, hg.injective.eq_iff]

variable {m k : ℕ}

/-- The area under the ROC curve. -/
noncomputable def auc (sp : Fin m → ℝ) (sn : Fin k → ℝ) : ℝ :=
  (∑ i, ∑ j, κ (sp i) (sn j)) / (m * k)

theorem auc_mem (sp : Fin m → ℝ) (sn : Fin k → ℝ) : 0 ≤ auc sp sn ∧ auc sp sn ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => (κ_mem _ _).1)
    (by positivity), ?_⟩
  rcases (show (0 : ℝ) ≤ m * k by positivity).eq_or_lt with h | h
  · rw [auc, ← h, div_zero]; norm_num
  rw [auc, div_le_one h]
  calc ∑ i, ∑ j, κ (sp i) (sn j) ≤ ∑ _i : Fin m, ∑ _j : Fin k, (1 : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => (κ_mem _ _).2
    _ = m * k := by simp

/-- **Reversing the scores reverses the AUC.** -/
theorem auc_neg (hm : 0 < m) (hk : 0 < k) (sp : Fin m → ℝ) (sn : Fin k → ℝ) :
    auc (fun i => -sp i) (fun j => -sn j) = 1 - auc sp sn := by
  have hmk : (m : ℝ) * k ≠ 0 := by positivity
  simp only [auc, κ_neg, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  field_simp

/-- **AUC depends only on the ranking.** -/
theorem auc_comp {g : ℝ → ℝ} (hg : StrictMono g) (sp : Fin m → ℝ) (sn : Fin k → ℝ) :
    auc (fun i => g (sp i)) (fun j => g (sn j)) = auc sp sn := by
  simp only [auc, κ_comp hg]

/-- **Perfect ranking.** -/
theorem auc_eq_one_iff (hm : 0 < m) (hk : 0 < k) (sp : Fin m → ℝ) (sn : Fin k → ℝ) :
    auc sp sn = 1 ↔ ∀ i j, sn j < sp i := by
  have hmk : (0 : ℝ) < m * k := by positivity
  rw [auc, div_eq_one_iff_eq hmk.ne']
  have htot : (m : ℝ) * k = ∑ _i : Fin m, ∑ _j : Fin k, (1 : ℝ) := by simp
  rw [htot]
  constructor
  · intro h i j
    have hle : ∀ i ∈ univ, ∑ j, κ (sp i) (sn j) ≤ ∑ _j : Fin k, (1 : ℝ) :=
      fun i _ => sum_le_sum fun j _ => (κ_mem _ _).2
    have hi := (sum_eq_sum_iff_of_le hle).1 h i (mem_univ _)
    have hle' : ∀ j ∈ univ, κ (sp i) (sn j) ≤ 1 := fun j _ => (κ_mem _ _).2
    have hij := (sum_eq_sum_iff_of_le hle').1 hi j (mem_univ _)
    by_contra hn
    unfold κ at hij
    simp only [hn, ↓reduceIte] at hij
    split_ifs at hij <;> norm_num at hij
  · intro h
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [κ, h i j]

/-- The tie-corrected true-positive rate at threshold `t`. -/
noncomputable def tpr (sp : Fin m → ℝ) (t : ℝ) : ℝ := (∑ i, κ (sp i) t) / m

/-- **The ROC area**: AUC is the average true-positive rate at the negatives' scores. -/
theorem auc_eq_mean_tpr (hm : 0 < m) (sp : Fin m → ℝ) (sn : Fin k → ℝ) :
    auc sp sn = (∑ j, tpr sp (sn j)) / k := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [auc, tpr, ← sum_div]
  rw [sum_comm, div_div]

/-- The rank of the `i`-th positive in the pooled sample. -/
noncomputable def rank (sp : Fin m → ℝ) (sn : Fin k → ℝ) (i : Fin m) : ℕ :=
  1 + #{i' | sp i' < sp i} + #{j | sn j < sp i}

/-- `U`: the number of correctly ordered (positive, negative) pairs. -/
noncomputable def U (sp : Fin m → ℝ) (sn : Fin k → ℝ) : ℕ := #{p : Fin m × Fin k | sn p.2 < sp p.1}

/-- Distinct scores: exactly half of the ordered pairs of positives are increasing. -/
theorem two_mul_card_lt {sp : Fin m → ℝ} (hsp : Function.Injective sp) :
    2 * #{p : Fin m × Fin m | sp p.2 < sp p.1} + m = m * m := by
  have hswap : #{p : Fin m × Fin m | sp p.2 < sp p.1} = #{p : Fin m × Fin m | sp p.1 < sp p.2} :=
    card_equiv (Equiv.prodComm _ _) fun p => by simp
  have hdiag : #{p : Fin m × Fin m | sp p.1 = sp p.2} = m := by
    rw [show (univ.filter fun p : Fin m × Fin m => sp p.1 = sp p.2) = univ.image fun i => (i, i)
      by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, hsp.eq_iff, Prod.mk.injEq]
        constructor
        · rintro rfl; exact ⟨a, rfl, rfl⟩
        · rintro ⟨c, rfl, rfl⟩; rfl]
    rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_univ, Fintype.card_fin]
  have hsplit : ∀ p : Fin m × Fin m,
      (if sp p.2 < sp p.1 then 1 else 0) + (if sp p.1 < sp p.2 then 1 else 0) +
        (if sp p.1 = sp p.2 then 1 else 0) = 1 := fun p => by
    rcases lt_trichotomy (sp p.1) (sp p.2) with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have := congrArg (fun f => ∑ p : Fin m × Fin m, f p) (funext hsplit)
  simp only [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, mul_one] at this
  rw [← hswap, hdiag] at this
  push_cast at this
  omega

/-- **The Mann–Whitney rank-sum identity**. -/
theorem rankSum {sp : Fin m → ℝ} (hsp : Function.Injective sp) (sn : Fin k → ℝ) :
    2 * ∑ i, rank sp sn i = m * (m + 1) + 2 * U sp sn := by
  have h1 : ∑ i, #{i' | sp i' < sp i} = #{p : Fin m × Fin m | sp p.2 < sp p.1} := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by rw [card_filter]
  have h2 : ∑ i, #{j | sn j < sp i} = U sp sn := by
    rw [U, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by rw [card_filter]
  have h3 := two_mul_card_lt hsp
  simp only [rank, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, h1, h2]
  nlinarith [h3]

end AUC
