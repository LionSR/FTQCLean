/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The weighted majority algorithm

`N` experts predict a binary outcome in each round. The weighted majority algorithm keeps a
weight `β^{mᵢ}` on expert `i`, where `mᵢ` is the number of mistakes expert `i` has made so far
and `0 < β < 1`. It predicts the label carrying the larger total weight.

**Theorem** (`WeightedMajority.pow_le`, Littlestone–Warmuth 1994). If the algorithm makes `M`
mistakes and expert `i` makes `mᵢ`, then `β^{mᵢ} ≤ N ((1 + β)/2)^M`. Equivalently
(`WeightedMajority.mistakes_le`),
`M ≤ (log N + mᵢ log(1/β)) / log(2/(1 + β))`; for `β = 1/2` this is about
`2.41 (mᵢ + log₂ N)`. The algorithm is deterministic and makes about as many mistakes as the
best expert, up to a constant factor and an additive `log N`.

**Proof.** When the algorithm errs, at least half of the total weight sat on wrong experts,
and that weight is multiplied by `β`. So the total weight shrinks by a factor of at least
`(1 + β)/2`. It starts at `N`, and it is at least the weight `β^{mᵢ}` of expert `i`.

## References

* N. Littlestone and M. K. Warmuth, *The weighted majority algorithm*, Inform. and Comput.
  108 (1994).
-/

open Finset Real

namespace WeightedMajority

variable {ι : Type*} [Fintype ι] (β : ℝ) (e : ℕ → ι → Bool) (y : ℕ → Bool)

/-- The number of mistakes of expert `i` before round `t`. -/
def expertMistakes (i : ι) (t : ℕ) : ℕ := #((range t).filter fun s => e s i ≠ y s)

/-- The weight of expert `i` in round `t`. -/
noncomputable def wt (t : ℕ) (i : ι) : ℝ := β ^ expertMistakes e y i t

/-- The weight on the experts predicting `b` in round `t`. -/
noncomputable def vote (t : ℕ) (b : Bool) : ℝ :=
  ∑ i ∈ univ.filter (fun i => e t i = b), wt β e y t i

/-- The weighted majority prediction. -/
noncomputable def pred (t : ℕ) : Bool := decide (vote β e y t false ≤ vote β e y t true)

/-- The number of mistakes of the algorithm before round `T`. -/
noncomputable def mistakes (T : ℕ) : ℕ := #((range T).filter fun t => pred β e y t ≠ y t)

/-- The total weight. -/
noncomputable def W (t : ℕ) : ℝ := ∑ i, wt β e y t i

variable {β}

omit [Fintype ι] in
theorem wt_succ (t : ℕ) (i : ι) :
    wt β e y (t + 1) i = if e t i = y t then wt β e y t i else β * wt β e y t i := by
  by_cases h : e t i = y t
  · simp only [wt, expertMistakes, range_add_one, filter_insert, h, ne_eq, not_true_eq_false,
      ↓reduceIte]
  · simp only [wt, expertMistakes, range_add_one, filter_insert, h, ne_eq, not_false_eq_true,
      ↓reduceIte]
    rw [card_insert_of_notMem (fun hm => by simp at hm), pow_succ, mul_comm]

theorem W_eq_vote (t : ℕ) : W β e y t = vote β e y t false + vote β e y t true := by
  rw [W, vote, vote, ← sum_filter_add_sum_filter_not univ (fun i => e t i = false)]
  congr 1
  exact sum_congr (filter_congr fun i _ => by simp) fun _ _ => rfl

theorem W_succ (t : ℕ) :
    W β e y (t + 1) = vote β e y t (y t) + β * vote β e y t (!y t) := by
  rw [W, vote, vote, mul_sum, ← sum_filter_add_sum_filter_not univ (fun i => e t i = y t)]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [wt_succ]; simp only [(mem_filter.1 hi).2, ↓reduceIte]
  · refine sum_congr (filter_congr fun i _ => ?_) fun i hi => ?_
    · cases e t i <;> cases y t <;> simp
    · have hne : ¬e t i = y t := by
        rw [(mem_filter.1 hi).2]
        cases y t <;> simp
      rw [wt_succ]
      simp only [hne, ↓reduceIte]

theorem vote_nonneg (hβ : 0 ≤ β) (t : ℕ) (b : Bool) : 0 ≤ vote β e y t b :=
  sum_nonneg fun _ _ => pow_nonneg hβ _

/-- On a mistake of the algorithm, the wrong side held at least half the weight. -/
theorem W_succ_le_mistake (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℕ} (h : pred β e y t ≠ y t) :
    W β e y (t + 1) ≤ (1 + β) / 2 * W β e y t := by
  rw [W_succ, W_eq_vote]
  have hf := vote_nonneg e y hβ0 t false
  have ht := vote_nonneg e y hβ0 t true
  cases hy : y t with
  | false =>
    have : vote β e y t false ≤ vote β e y t true := by
      simpa [pred, hy] using h
    simp only [Bool.not_false]
    nlinarith
  | true =>
    have : vote β e y t true < vote β e y t false := by
      simpa [pred, hy] using h
    simp only [Bool.not_true]
    nlinarith

theorem W_succ_le (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℕ) : W β e y (t + 1) ≤ W β e y t := by
  rw [W_succ, W_eq_vote]
  have hf := vote_nonneg e y hβ0 t false
  have ht := vote_nonneg e y hβ0 t true
  cases y t <;> simp only [Bool.not_false, Bool.not_true] <;> nlinarith

/-- The total weight after `T` rounds is at most `N ((1 + β)/2)^M`. -/
theorem W_le (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (T : ℕ) :
    W β e y T ≤ Fintype.card ι * ((1 + β) / 2) ^ mistakes β e y T := by
  induction T with
  | zero => simp [W, wt, expertMistakes, mistakes]
  | succ T ih =>
    have hM : mistakes β e y (T + 1) =
        mistakes β e y T + if pred β e y T ≠ y T then 1 else 0 := by
      simp only [mistakes, range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => by simp at hm)]
      · rfl
    rw [hM]
    have hc : 0 ≤ (1 + β) / 2 := by linarith
    split_ifs with h
    · calc W β e y (T + 1) ≤ (1 + β) / 2 * W β e y T := W_succ_le_mistake e y hβ0 hβ1 h
        _ ≤ (1 + β) / 2 * (Fintype.card ι * ((1 + β) / 2) ^ mistakes β e y T) :=
            mul_le_mul_of_nonneg_left ih hc
        _ = Fintype.card ι * ((1 + β) / 2) ^ (mistakes β e y T + 1) := by ring
    · simpa using (W_succ_le e y hβ0 hβ1 T).trans ih

/-- **The weighted majority bound**: `β^{mᵢ} ≤ N ((1 + β)/2)^M`. -/
theorem pow_le (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (T : ℕ) (i : ι) :
    β ^ expertMistakes e y i T ≤ Fintype.card ι * ((1 + β) / 2) ^ mistakes β e y T :=
  (single_le_sum (f := wt β e y T) (fun _ _ => pow_nonneg hβ0 _) (mem_univ i)).trans
    (W_le e y hβ0 hβ1 T)

/-- **The weighted majority mistake bound**:
`M log(2/(1 + β)) ≤ log N + mᵢ log(1/β)`. -/
theorem mistakes_le (hβ0 : 0 < β) (hβ1 : β < 1) (T : ℕ) (i : ι) :
    mistakes β e y T * log (2 / (1 + β)) ≤
      log (Fintype.card ι) + expertMistakes e y i T * log (1 / β) := by
  have hN : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hc : 0 < (1 + β) / 2 := by linarith
  have h := log_le_log (pow_pos hβ0 _) (pow_le e y hβ0.le hβ1.le T i)
  rw [log_mul hN.ne' (pow_pos hc _).ne', log_pow, log_pow] at h
  rw [show (2 : ℝ) / (1 + β) = ((1 + β) / 2)⁻¹ by field_simp, log_inv, one_div, log_inv]
  linarith

end WeightedMajority
