/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-!
# The Winnow algorithm learns sparse disjunctions with logarithmically many mistakes

Examples are Boolean vectors `x ∈ {0,1}ⁿ`. The target is a monotone disjunction
`y = ⋁_{i ∈ R} xᵢ` of `k = |R|` relevant variables. Winnow (Littlestone's Winnow2) keeps
weights `wᵢ`, all initially `1`. It predicts `1` iff the active weight `∑_{xᵢ = 1} wᵢ` is at
least `n`. On a false negative it doubles the weights of the active variables (*promotion*). On a
false positive it halves them (*demotion*).

**Theorem** (`Winnow.mistakes_le`, Littlestone 1988). On every sequence labelled by a
disjunction of `k` variables, Winnow makes at most `2 + 3k(⌊log₂ n⌋ + 1)` mistakes. The bound
is logarithmic in `n`, whereas the perceptron can need `Ω(n)` mistakes.

**Proof.**
* Relevant weights are never demoted, since on a negative example every relevant variable is
  inactive. So `wᵢ = 2^{pᵢ}` for `i ∈ R`, where `pᵢ` counts promotions of `i`.
* Weights stay at most `2n`, since a promoted weight was below the threshold `n`. So
  `pᵢ ≤ log₂(2n)`.
* Each promotion promotes some relevant variable, so `P ≤ ∑_{i ∈ R} pᵢ ≤ k (log₂ n + 1)`.
* The total weight starts at `n`, grows by less than `n` per promotion and shrinks by at least
  `n/2` per demotion. It stays nonnegative, so `D ≤ 2 + 2P`.

## References

* N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*, Machine Learning 2 (1988).
-/

open Finset

namespace Winnow

variable {n : ℕ} (R : Finset (Fin n)) (xs : ℕ → Fin n → Bool)

/-- The label `y = ⋁_{i ∈ R} xᵢ`. -/
def label (t : ℕ) : Prop := ∃ i ∈ R, xs t i = true

instance (t : ℕ) : Decidable (label R xs t) := by unfold label; infer_instance

/-- The active weight `∑_{xᵢ = 1} wᵢ`. -/
noncomputable def act (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i ∈ univ.filter (fun i => x i = true), w i

/-- The Winnow weights. -/
noncomputable def wt : ℕ → Fin n → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun i =>
    if label R xs t ∧ act (wt t) (xs t) < n then (if xs t i then 2 * wt t i else wt t i)
    else if ¬label R xs t ∧ (n : ℝ) ≤ act (wt t) (xs t) then
      (if xs t i then wt t i / 2 else wt t i)
    else wt t i

/-- A promotion (false negative) happens in round `t`. -/
def Promo (t : ℕ) : Prop := label R xs t ∧ act (wt R xs t) (xs t) < n

/-- A demotion (false positive) happens in round `t`. -/
def Demo (t : ℕ) : Prop := ¬label R xs t ∧ (n : ℝ) ≤ act (wt R xs t) (xs t)

noncomputable instance (t : ℕ) : Decidable (Promo R xs t) := by unfold Promo; infer_instance
noncomputable instance (t : ℕ) : Decidable (Demo R xs t) := by unfold Demo; infer_instance

/-- The number of promotions before round `T`. -/
noncomputable def P (T : ℕ) : ℕ := #((range T).filter (Promo R xs))

/-- The number of demotions before round `T`. -/
noncomputable def D (T : ℕ) : ℕ := #((range T).filter (Demo R xs))

/-- The number of promotions of variable `i` before round `T`. -/
noncomputable def promos (i : Fin n) (T : ℕ) : ℕ :=
  #((range T).filter fun t => Promo R xs t ∧ xs t i = true)

/-- Winnow's mistakes are exactly its promotions and demotions. -/
theorem mistake_iff (t : ℕ) :
    (decide (label R xs t) ≠ decide ((n : ℝ) ≤ act (wt R xs t) (xs t))) ↔
      Promo R xs t ∨ Demo R xs t := by
  simp only [Promo, Demo, ne_eq, decide_eq_decide]
  rw [← not_le]
  tauto

theorem not_promo_demo (t : ℕ) : ¬(Promo R xs t ∧ Demo R xs t) := fun h => h.2.1 h.1.1

theorem wt_succ_promo {t : ℕ} (h : Promo R xs t) (i : Fin n) :
    wt R xs (t + 1) i = if xs t i then 2 * wt R xs t i else wt R xs t i := by
  have h' : label R xs t ∧ act (wt R xs t) (xs t) < n := h
  simp only [wt]
  rw [ite_eq_left_of_eq_true _ _ (eq_true h')]

theorem wt_succ_demo {t : ℕ} (h : Demo R xs t) (i : Fin n) :
    wt R xs (t + 1) i = if xs t i then wt R xs t i / 2 else wt R xs t i := by
  have hp : ¬Promo R xs t := fun hp => not_promo_demo R xs t ⟨hp, h⟩
  have hp' : ¬(label R xs t ∧ act (wt R xs t) (xs t) < n) := hp
  have h' : ¬label R xs t ∧ (n : ℝ) ≤ act (wt R xs t) (xs t) := h
  simp only [wt]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp'), ite_eq_left_of_eq_true _ _ (eq_true h')]

theorem wt_succ_other {t : ℕ} (h1 : ¬Promo R xs t) (h2 : ¬Demo R xs t) (i : Fin n) :
    wt R xs (t + 1) i = wt R xs t i := by
  have h1' : ¬(label R xs t ∧ act (wt R xs t) (xs t) < n) := h1
  have h2' : ¬(¬label R xs t ∧ (n : ℝ) ≤ act (wt R xs t) (xs t)) := h2
  simp only [wt]
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h2')]

theorem wt_pos (t : ℕ) (i : Fin n) : 0 < wt R xs t i := by
  induction t generalizing i with
  | zero => simp [wt]
  | succ t ih =>
    by_cases h1 : Promo R xs t
    · rw [wt_succ_promo R xs h1]; split_ifs <;> linarith [ih i]
    by_cases h2 : Demo R xs t
    · rw [wt_succ_demo R xs h2]; split_ifs <;> linarith [ih i]
    · rw [wt_succ_other R xs h1 h2]; exact ih i

theorem le_act {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x : Fin n → Bool} {i : Fin n}
    (hi : x i = true) : w i ≤ act w x :=
  single_le_sum (f := w) (fun j _ => hw j) (mem_filter.2 ⟨mem_univ _, hi⟩)

/-- Weights never exceed `2n`. -/
theorem wt_le (hn : 1 ≤ n) (t : ℕ) (i : Fin n) : wt R xs t i ≤ 2 * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction t generalizing i with
  | zero => simp only [wt]; linarith
  | succ t ih =>
    have hpos := wt_pos R xs t
    by_cases h1 : Promo R xs t
    · rw [wt_succ_promo R xs h1]
      split_ifs with hi
      · have := le_act (fun j => (hpos j).le) hi
        linarith [h1.2]
      · exact ih i
    by_cases h2 : Demo R xs t
    · rw [wt_succ_demo R xs h2]
      split_ifs <;> linarith [ih i, hpos i]
    · rw [wt_succ_other R xs h1 h2]; exact ih i

/-- Relevant weights are powers of two: `wᵢ = 2^{pᵢ}` for `i ∈ R`. -/
theorem wt_relevant {i : Fin n} (hi : i ∈ R) (T : ℕ) :
    wt R xs T i = 2 ^ promos R xs i T := by
  induction T with
  | zero => simp [wt, promos]
  | succ T ih =>
    have hP : promos R xs i (T + 1) =
        promos R xs i T + if Promo R xs T ∧ xs T i = true then 1 else 0 := by
      simp only [promos, range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => by simp at hm)]
      · rfl
    rw [hP]
    by_cases h1 : Promo R xs T
    · rw [wt_succ_promo R xs h1]
      by_cases hx : xs T i = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, hx⟩), ih, pow_succ]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h => hx h.2)), ih, add_zero]
    by_cases h2 : Demo R xs T
    · rw [wt_succ_demo R xs h2]
      have hx : ¬xs T i = true := fun hc => h2.1 ⟨i, hi, hc⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 h.1)), ih, add_zero]
    · rw [wt_succ_other R xs h1 h2,
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 h.1)), ih, add_zero]

/-- Each relevant variable is promoted at most `⌊log₂ n⌋ + 1` times. -/
theorem promos_le (hn : 1 ≤ n) {i : Fin n} (hi : i ∈ R) (T : ℕ) :
    promos R xs i T ≤ Nat.log 2 n + 1 := by
  have h := wt_le R xs hn T i
  rw [wt_relevant R xs hi] at h
  have h' : 2 ^ promos R xs i T ≤ n * 2 := by
    have : ((2 ^ promos R xs i T : ℕ) : ℝ) ≤ ((n * 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  rw [← Nat.log_mul_base (by norm_num) (by omega)]
  exact Nat.le_log_of_pow_le (by norm_num) h'

/-- Each promotion promotes a relevant variable: `P ≤ ∑_{i ∈ R} pᵢ`. -/
theorem P_le_sum (T : ℕ) : P R xs T ≤ ∑ i ∈ R, promos R xs i T := by
  classical
  simp only [P, promos, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h
  · obtain ⟨i, hi, hx⟩ := h.1
    calc 1 = (if Promo R xs t ∧ xs t i = true then 1 else 0) := by simp [h, hx]
      _ ≤ ∑ j ∈ R, if Promo R xs t ∧ xs t j = true then 1 else 0 :=
        single_le_sum (f := fun j => if Promo R xs t ∧ xs t j = true then 1 else 0)
          (fun _ _ => Nat.zero_le _) hi
  · exact Nat.zero_le _

/-- The total weight. -/
noncomputable def W (T : ℕ) : ℝ := ∑ i, wt R xs T i

theorem W_succ_promo {t : ℕ} (h : Promo R xs t) :
    W R xs (t + 1) = W R xs t + act (wt R xs t) (xs t) := by
  simp only [W, wt_succ_promo R xs h, act]
  rw [← sum_filter_add_sum_filter_not univ (fun i => xs t i = true),
    ← sum_filter_add_sum_filter_not univ (fun i => xs t i = true) (f := wt R xs t)]
  rw [sum_congr rfl fun i hi => ite_eq_left_of_eq_true _ _ (eq_true (mem_filter.1 hi).2),
    sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (mem_filter.1 hi).2)]
  rw [← mul_sum]
  ring

theorem W_succ_demo {t : ℕ} (h : Demo R xs t) :
    W R xs (t + 1) = W R xs t - act (wt R xs t) (xs t) / 2 := by
  simp only [W, wt_succ_demo R xs h, act]
  rw [← sum_filter_add_sum_filter_not univ (fun i => xs t i = true),
    ← sum_filter_add_sum_filter_not univ (fun i => xs t i = true) (f := wt R xs t)]
  rw [sum_congr rfl fun i hi => ite_eq_left_of_eq_true _ _ (eq_true (mem_filter.1 hi).2),
    sum_congr rfl fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (mem_filter.1 hi).2)]
  rw [← sum_div]
  ring

/-- The weight budget: `W_T ≤ n + n P_T - (n/2) D_T`. -/
theorem W_le (T : ℕ) : W R xs T ≤ n + n * P R xs T - n / 2 * D R xs T := by
  induction T with
  | zero => simp [W, wt, P, D]
  | succ T ih =>
    have hP : (P R xs (T + 1) : ℝ) = P R xs T + if Promo R xs T then 1 else 0 := by
      simp only [P, range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => by simp at hm)]; push_cast; ring
      · simp
    have hD : (D R xs (T + 1) : ℝ) = D R xs T + if Demo R xs T then 1 else 0 := by
      simp only [D, range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => by simp at hm)]; push_cast; ring
      · simp
    rw [hP, hD]
    by_cases h1 : Promo R xs T
    · have h2 : ¬Demo R xs T := fun h2 => not_promo_demo R xs T ⟨h1, h2⟩
      rw [W_succ_promo R xs h1]
      simp only [h1, h2, ↓reduceIte]
      linarith [h1.2]
    by_cases h2 : Demo R xs T
    · rw [W_succ_demo R xs h2]
      simp only [h1, h2, ↓reduceIte]
      linarith [h2.2]
    · have : W R xs (T + 1) = W R xs T := by
        simp only [W, wt_succ_other R xs h1 h2]
      rw [this]
      simp only [h1, h2, ↓reduceIte]
      linarith

/-- Demotions are paid for by promotions: `D ≤ 2 + 2P`. -/
theorem D_le (hn : 1 ≤ n) (T : ℕ) : D R xs T ≤ 2 + 2 * P R xs T := by
  have hW : 0 ≤ W R xs T := sum_nonneg fun i _ => (wt_pos R xs T i).le
  have h := W_le R xs T
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (D R xs T : ℝ) ≤ 2 + 2 * P R xs T := by
    have h' : n / 2 * (D R xs T : ℝ) ≤ n / 2 * (2 + 2 * P R xs T) := by nlinarith
    exact le_of_mul_le_mul_left h' (by positivity)
  exact_mod_cast this

/-- **Winnow's mistake bound**: on every sequence labelled by a disjunction of the variables in
`R`, Winnow makes at most `2 + 3 |R| (⌊log₂ n⌋ + 1)` mistakes. -/
theorem mistakes_le (hn : 1 ≤ n) (T : ℕ) :
    #((range T).filter fun t =>
      decide (label R xs t) ≠ decide ((n : ℝ) ≤ act (wt R xs t) (xs t))) ≤
      2 + 3 * #R * (Nat.log 2 n + 1) := by
  classical
  have hsplit : #((range T).filter fun t =>
      decide (label R xs t) ≠ decide ((n : ℝ) ≤ act (wt R xs t) (xs t))) =
      P R xs T + D R xs T := by
    rw [P, D, ← card_union_of_disjoint]
    · congr 1
      ext t
      simp only [mem_filter, mem_union, mistake_iff]
      tauto
    · exact disjoint_filter.2 fun t _ h1 h2 => not_promo_demo R xs t ⟨h1, h2⟩
  have hPk : P R xs T ≤ #R * (Nat.log 2 n + 1) := by
    calc P R xs T ≤ ∑ i ∈ R, promos R xs i T := P_le_sum R xs T
      _ ≤ ∑ _i ∈ R, (Nat.log 2 n + 1) := sum_le_sum fun i hi => promos_le R xs hn hi T
      _ = #R * (Nat.log 2 n + 1) := by rw [sum_const, smul_eq_mul]
  rw [hsplit]
  have := D_le R xs hn T
  nlinarith

end Winnow
