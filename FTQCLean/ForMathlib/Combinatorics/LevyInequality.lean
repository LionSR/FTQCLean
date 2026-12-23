/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Ottaviani

/-!
# Lévy's reflection inequality

Let `S_k = ∑_{i < k} φᵢ(xᵢ)` be partial sums of independent **symmetric** summands under a
product law `rⁿ` on a finite set: there are involutions `σᵢ` of `α` preserving `r` with
`φᵢ(σᵢ c) = -φᵢ(c)`.

* `E_reflect`: flipping the coordinates `≥ k` by the `σᵢ` preserves the product law.
* `half_le_prob_sub_nonneg`: hence `Pr[S_n - S_k ≥ 0] ≥ 1/2`.
* `levy`: **Lévy's inequality** `Pr[max_{k ≤ n} S_k ≥ t] ≤ 2 Pr[S_n ≥ t]`.
* `levy_abs`: for `t > 0`, `Pr[max_{k ≤ n} |S_k| ≥ t] ≤ 2 Pr[|S_n| ≥ t]`.

**Proof.** Let `A_k` be the first time `S_k ≥ t`. Then `A_k` depends on the coordinates `< k`
and `S_n - S_k` on those `≥ k`, so `Pr[A_k, S_n ≥ t] ≥ Pr[A_k, S_n - S_k ≥ 0] =
Pr[A_k] Pr[S_n - S_k ≥ 0] ≥ Pr[A_k] / 2`; sum over the disjoint `A_k`.
-/

open Finset EfronStein KolmogorovMaximal Etemadi Ottaviani

namespace LevyInequality

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- Reflect the coordinates `≥ k`. -/
def reflect (σ : Fin n → α → α) (k : ℕ) (x : Fin n → α) : Fin n → α :=
  fun i => if k ≤ (i : ℕ) then σ i (x i) else x i

omit [Fintype α] in
theorem reflect_involutive (σ : Fin n → α → α) (hσ : ∀ i, Function.Involutive (σ i)) (k : ℕ) :
    Function.Involutive (reflect σ k) := by
  intro x; funext i
  simp only [reflect]
  split_ifs with h
  · exact hσ i (x i)
  · rfl

/-- Reflecting coordinates preserves the product law. -/
theorem E_reflect (σ : Fin n → α → α) (hσ : ∀ i, Function.Involutive (σ i))
    (hrσ : ∀ i c, r (σ i c) = r c) (k : ℕ) (f : (Fin n → α) → ℝ) :
    E r (fun x => f (reflect σ k x)) = E r f := by
  simp only [E]
  rw [← Equiv.sum_comp (reflect_involutive σ hσ k).toPerm]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.Involutive.coe_toPerm, reflect_involutive σ hσ k x]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [reflect]
  split_ifs
  · exact hrσ i (x i)
  · rfl

omit [Fintype α] in
theorem sub_reflect (σ : Fin n → α → α) (φ : Fin n → α → ℝ) (hφ : ∀ i c, φ i (σ i c) = -φ i c)
    (k : ℕ) (x : Fin n → α) :
    S φ n (reflect σ k x) - S φ k (reflect σ k x) = -(S φ n x - S φ k x) := by
  rw [S_sub, S_sub, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_filter] at hi
  simp only [reflect, hi.2, ↓reduceIte, hφ]

open Classical in
/-- By symmetry, `Pr[S_n - S_k ≥ 0] ≥ 1/2`. -/
theorem half_le_prob_sub_nonneg (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1)
    (σ : Fin n → α → α) (hσ : ∀ i, Function.Involutive (σ i)) (hrσ : ∀ i c, r (σ i c) = r c)
    (φ : Fin n → α → ℝ) (hφ : ∀ i c, φ i (σ i c) = -φ i c) (k : ℕ) :
    1 / 2 ≤ E r (fun x => if 0 ≤ S φ n x - S φ k x then 1 else 0) := by
  set P := E r (fun x => if 0 ≤ S φ n x - S φ k x then (1 : ℝ) else 0)
  have hrefl : E r (fun x => if S φ n x - S φ k x ≤ 0 then (1 : ℝ) else 0) = P := by
    rw [← E_reflect σ hσ hrσ k]
    congr 1; funext x
    simp only [sub_reflect σ φ hφ k x, neg_nonpos]
  have hcov : ∀ x, (1 : ℝ) ≤ (if 0 ≤ S φ n x - S φ k x then 1 else 0) +
      (if S φ n x - S φ k x ≤ 0 then 1 else 0) := by
    intro x
    rcases le_total 0 (S φ n x - S φ k x) with h | h
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have := E_mono hr0 hcov
  rw [E_add, E_const hr1, hrefl] at this
  linarith

omit [Fintype α] in
/-- The one-sided first-passage event at time `k` depends only on the coordinates `< k`. -/
theorem first_up_congr (φ : Fin n → α → ℝ) (t : ℝ) (k : ℕ) (x y : Fin n → α)
    (hxy : ∀ i : Fin n, (i : ℕ) < k → x i = y i) :
    (t ≤ S φ k x ∧ ∀ j < k, S φ j x < t) ↔ (t ≤ S φ k y ∧ ∀ j < k, S φ j y < t) := by
  have hS : ∀ j ≤ k, S φ j x = S φ j y := fun j hj =>
    sum_congr rfl fun i hi => by
      rw [hxy i (by simp only [mem_filter] at hi; omega)]
  rw [hS k le_rfl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [← hS j hj.le]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [hS j hj.le]; exact h2 j hj⟩

open Classical in
/-- **Lévy's inequality**: `Pr[max_{k ≤ n} S_k ≥ t] ≤ 2 Pr[S_n ≥ t]` for symmetric summands. -/
theorem levy (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1)
    (σ : Fin n → α → α) (hσ : ∀ i, Function.Involutive (σ i)) (hrσ : ∀ i c, r (σ i c) = r c)
    (φ : Fin n → α → ℝ) (hφ : ∀ i c, φ i (σ i c) = -φ i c) (t : ℝ) :
    E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) ≤
      2 * E r (fun x => if t ≤ S φ n x then 1 else 0) := by
  set A : ℕ → (Fin n → α) → ℝ := fun k x =>
    if t ≤ S φ k x ∧ ∀ j < k, S φ j x < t then 1 else 0
  set C : ℕ → (Fin n → α) → ℝ := fun k x => if 0 ≤ S φ n x - S φ k x then 1 else 0
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hC0 : ∀ k x, 0 ≤ C k x := fun k x => by simp only [C]; split_ifs <;> norm_num
  have hindep : ∀ k, E r (fun x => A k x * C k x) = E r (A k) * E r (C k) := fun k =>
    E_mul_of_disjoint hr1 {i | (i : ℕ) < k} _ _
      (fun x y hxy => by simp only [A, first_up_congr φ t k x y hxy])
      (fun x y hxy => by simp only [C, sub_congr φ k x y hxy])
  -- covering by first-passage events
  have hcover : ∀ x, (if ∃ k ≤ n, t ≤ S φ k x then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (n + 1), A k x := by
    intro x
    split_ifs with h
    · have hk : Nat.find h ≤ n ∧ t ≤ S φ (Nat.find h) x := Nat.find_spec h
      have hf : t ≤ S φ (Nat.find h) x ∧ ∀ j < Nat.find h, S φ j x < t :=
        ⟨hk.2, fun j hj => by
          have := Nat.find_min h hj
          push Not at this
          exact this (by omega)⟩
      have := single_le_sum (f := fun j => A j x) (fun j _ => hA0 j x)
        (mem_range.mpr (Nat.lt_succ_of_le hk.1))
      have hAk : A (Nat.find h) x = 1 := by
        simp only [A]; rw [ite_eq_left_of_eq_true _ _ (eq_true hf)]
      calc (1 : ℝ) = A (Nat.find h) x := hAk.symm
        _ ≤ _ := this
    · exact sum_nonneg fun j _ => hA0 j x
  -- disjointness, and on `A_k ∩ C_k` we have `S_n ≥ t`
  have hpt : ∀ x, ∑ k ∈ range (n + 1), A k x * C k x ≤ if t ≤ S φ n x then 1 else 0 := by
    intro x
    split_ifs with h
    · by_contra hgt
      push Not at hgt
      have hle : ∀ k ∈ range (n + 1), A k x * C k x ≤ A k x := fun k _ => by
        have : C k x ≤ 1 := by simp only [C]; split_ifs <;> norm_num
        nlinarith [hA0 k x]
      have hgt' : 1 < ∑ k ∈ range (n + 1), A k x := hgt.trans_le (sum_le_sum hle)
      have : 1 < #((range (n + 1)).filter fun k =>
          t ≤ S φ k x ∧ ∀ j < k, S φ j x < t) := by
        simp only [A] at hgt'
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one] at hgt'
        exact_mod_cast hgt'
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp this
      simp only [mem_filter] at hu hv
      rcases lt_or_gt_of_ne huv with h' | h'
      · exact absurd hu.2.1 (not_le.mpr (hv.2.2 u h'))
      · exact absurd hv.2.1 (not_le.mpr (hu.2.2 v h'))
    · refine (sum_eq_zero fun k _ => ?_).le
      simp only [A, C]
      split_ifs with h1 h2 <;> try norm_num
      exact h (by linarith [h1.1])
  calc E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0)
      ≤ ∑ k ∈ range (n + 1), E r (A k) := by rw [← E_sum]; exact E_mono hr0 hcover
    _ = 2 * ∑ k ∈ range (n + 1), E r (A k) * (1 / 2) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ 2 * ∑ k ∈ range (n + 1), E r (A k) * E r (C k) := by
        gcongr with k hk
        · exact E_nonneg hr0 (hA0 k)
        · exact half_le_prob_sub_nonneg hr0 hr1 σ hσ hrσ φ hφ k
    _ = 2 * E r (fun x => ∑ k ∈ range (n + 1), A k x * C k x) := by
        rw [E_sum]; congr 1; exact sum_congr rfl fun k _ => (hindep k).symm
    _ ≤ _ := by gcongr; exact E_mono hr0 hpt

omit [Fintype α] in
theorem S_neg (φ : Fin n → α → ℝ) (k : ℕ) (x : Fin n → α) :
    S (fun i c => -φ i c) k x = -S φ k x := by
  simp only [S, sum_neg_distrib]

open Classical in
/-- **Lévy's inequality, two-sided**: `Pr[max_{k ≤ n} |S_k| ≥ t] ≤ 2 Pr[|S_n| ≥ t]`. -/
theorem levy_abs (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1)
    (σ : Fin n → α → α) (hσ : ∀ i, Function.Involutive (σ i)) (hrσ : ∀ i c, r (σ i c) = r c)
    (φ : Fin n → α → ℝ) (hφ : ∀ i c, φ i (σ i c) = -φ i c) {t : ℝ} (ht : 0 < t) :
    E r (fun x => if ∃ k ≤ n, t ≤ |S φ k x| then 1 else 0) ≤
      2 * E r (fun x => if t ≤ |S φ n x| then 1 else 0) := by
  have h1 := levy hr0 hr1 σ hσ hrσ φ hφ t
  have h2 := levy hr0 hr1 σ hσ hrσ (fun i c => -φ i c) (fun i c => by rw [hφ]) t
  simp only [S_neg] at h2
  have hcov : ∀ x, (if ∃ k ≤ n, t ≤ |S φ k x| then (1 : ℝ) else 0) ≤
      (if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) + (if ∃ k ≤ n, t ≤ -S φ k x then 1 else 0) := by
    intro x
    by_cases h : ∃ k ≤ n, t ≤ |S φ k x|
    · obtain ⟨k, hk, habs⟩ := h
      rcases le_abs'.mp habs with hl | hl
      · have h' : ∃ k ≤ n, t ≤ -S φ k x := ⟨k, hk, by linarith⟩
        simp only [h', ↓reduceIte]; split_ifs <;> norm_num
      · have h' : ∃ k ≤ n, t ≤ S φ k x := ⟨k, hk, hl⟩
        simp only [h', ↓reduceIte]; split_ifs <;> norm_num
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have hsplit : ∀ x, (if t ≤ S φ n x then (1 : ℝ) else 0) + (if t ≤ -S φ n x then 1 else 0) =
      if t ≤ |S φ n x| then 1 else 0 := by
    intro x
    rcases le_or_gt t (S φ n x) with h | h
    · have h' : ¬ t ≤ -S φ n x := by linarith
      have h'' : t ≤ |S φ n x| := le_abs.mpr (Or.inl h)
      norm_num [h, h', h'']
    · by_cases h' : t ≤ -S φ n x
      · have h'' : t ≤ |S φ n x| := le_abs.mpr (Or.inr h')
        norm_num [not_le.mpr h, h', h'']
      · have h'' : ¬ t ≤ |S φ n x| := by
          rw [le_abs]; push Not; exact ⟨h, not_le.mp h'⟩
        norm_num [not_le.mpr h, h', h'']
  have := E_mono hr0 hcov
  rw [E_add] at this
  have e := congrArg (E r) (funext hsplit)
  rw [E_add] at e
  linarith

end LevyInequality
