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

**Proof.** Let `k` be the first time with `S_k ≥ t`. If `S_n < t`, then `S_n - S_k < 0`, which has
probability at most `1/2`; apply `Etemadi.prob_le_of_firstTime`.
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

open Classical in
/-- **Lévy's inequality**: `Pr[max_{k ≤ n} S_k ≥ t] ≤ 2 Pr[S_n ≥ t]` for symmetric summands. -/
theorem levy (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1)
    (σ : Fin n → α → α) (hσ : ∀ i, Function.Involutive (σ i)) (hrσ : ∀ i c, r (σ i c) = r c)
    (φ : Fin n → α → ℝ) (hφ : ∀ i c, φ i (σ i c) = -φ i c) (t : ℝ) :
    E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) ≤
      2 * E r (fun x => if t ≤ S φ n x then 1 else 0) := by
  have h := prob_le_of_firstTime hr0 hr1 (q := 1 / 2) (P := fun k x => t ≤ S φ k x)
    (D := fun k x => ¬0 ≤ S φ n x - S φ k x) (X := fun x => t ≤ S φ n x)
    (fun k x y hxy => by rw [S_congr φ le_rfl hxy]) (fun k x y hxy => by rw [sub_congr φ k x y hxy])
    (fun k _ => by
      rw [E_not hr1]
      linarith [half_le_prob_sub_nonneg hr0 hr1 σ hσ hrσ φ hφ k])
    (fun _ h => h) fun k _ x _ hk _ => or_iff_not_imp_left.2 fun hn h0 => hn (by linarith)
  linarith

omit [Fintype α] in
theorem S_neg (φ : Fin n → α → ℝ) (k : ℕ) (x : Fin n → α) :
    S (fun i c => -φ i c) k x = -S φ k x := by
  simp only [S, sum_neg_distrib]

omit [Fintype α] in
open Classical in
/-- If some `|S_k|` reaches `t`, some `S_k` or some `-S_k` does. -/
theorem ite_exists_le_abs_le (φ : Fin n → α → ℝ) (t : ℝ) (x : Fin n → α) :
    (if ∃ k ≤ n, t ≤ |S φ k x| then (1 : ℝ) else 0) ≤
      (if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) + (if ∃ k ≤ n, t ≤ -S φ k x then 1 else 0) := by
  by_cases h : ∃ k ≤ n, t ≤ |S φ k x|
  · obtain ⟨k, hk, habs⟩ := h
    rcases le_abs'.mp habs with hl | hl
    · have h' : ∃ k ≤ n, t ≤ -S φ k x := ⟨k, hk, by linarith⟩
      simp only [h', ↓reduceIte]; split_ifs <;> norm_num
    · have h' : ∃ k ≤ n, t ≤ S φ k x := ⟨k, hk, hl⟩
      simp only [h', ↓reduceIte]; split_ifs <;> norm_num
  · simp only [h, ↓reduceIte]; split_ifs <;> norm_num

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
  have := E_mono hr0 (ite_exists_le_abs_le φ t)
  rw [E_add] at this
  have e := congrArg (E r) (funext hsplit)
  rw [E_add] at e
  linarith

end LevyInequality
