/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Etemadi

/-!
# The Ottaviani–Skorokhod inequality

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent summands under a product law:

**Theorem** (`Ottaviani.ottaviani`). If `Pr[|S_n - S_k| < α] ≥ c ≥ 0` for every `k ≤ n`, then
`c · Pr[max_{k ≤ n} |S_k| ≥ 2α] ≤ Pr[|S_n| > α]`.

The first-passage bookkeeping is isolated in reusable lemmas: the first-passage indicators
`A_k` cover the maximal event (`one_le_sum_first`), are disjoint (`sum_first_le_one`), and
`A_k` depends only on the coordinates `< k` (`first_congr`), while `S_n - S_k` depends only on
the coordinates `≥ k` (`sub_congr`).

**Proof.** `c Pr[A_k] ≤ Pr[A_k] Pr[|S_n - S_k| < α] = Pr[A_k, |S_n - S_k| < α]` by independence,
and on `A_k ∩ {|S_n - S_k| < α}` we have `|S_n| > 2α - α = α`; the `A_k` are disjoint.
-/

open Finset EfronStein KolmogorovMaximal Etemadi

namespace Ottaviani

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

omit [Fintype α] in
/-- The first-passage event at time `k` depends only on the coordinates `< k`. -/
theorem first_congr (φ : Fin n → α → ℝ) (t : ℝ) (k : ℕ) (x y : Fin n → α)
    (hxy : ∀ i : Fin n, (i : ℕ) < k → x i = y i) : first φ t k x ↔ first φ t k y := by
  have hS : ∀ j ≤ k, S φ j x = S φ j y := fun j hj =>
    sum_congr rfl fun i hi => by
      rw [hxy i (by simp only [mem_filter] at hi; omega)]
  simp only [first, hS k le_rfl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [← hS j hj.le]; exact h2 j hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by rw [hS j hj.le]; exact h2 j hj⟩

omit [Fintype α] in
/-- The increment `S_n - S_k` depends only on the coordinates `≥ k`. -/
theorem sub_congr (φ : Fin n → α → ℝ) (k : ℕ) (x y : Fin n → α)
    (hxy : ∀ i : Fin n, ¬ (i : ℕ) < k → x i = y i) :
    S φ n x - S φ k x = S φ n y - S φ k y := by
  rw [S_sub, S_sub]
  refine sum_congr rfl fun i hi => ?_
  rw [hxy i (by simp only [mem_filter] at hi; omega)]

open Classical in
omit [Fintype α] in
/-- The first-passage events are disjoint. -/
theorem sum_first_le_one (φ : Fin n → α → ℝ) (t : ℝ) (m : ℕ) (x : Fin n → α) :
    ∑ k ∈ range m, (if first φ t k x then (1 : ℝ) else 0) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have : 1 < #((range m).filter fun k => first φ t k x) := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one] at hgt
    exact_mod_cast hgt
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp this
  simp only [mem_filter] at hu hv
  rcases lt_or_gt_of_ne huv with h | h
  · exact absurd hu.2.1 (not_le.mpr (hv.2.2 u h))
  · exact absurd hv.2.1 (not_le.mpr (hu.2.2 v h))

open Classical in
omit [Fintype α] in
/-- If the maximal event occurs, some first-passage event occurs. -/
theorem exists_first (φ : Fin n → α → ℝ) (t : ℝ) (x : Fin n → α)
    (h : ∃ k ≤ n, t ≤ |S φ k x|) : ∃ k ≤ n, first φ t k x := by
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj => ?_⟩
  have := Nat.find_min h hj
  push Not at this
  exact this (by have := (Nat.find_spec h).1; omega)

open Classical in
omit [Fintype α] in
/-- The first-passage indicators cover the maximal event. -/
theorem one_le_sum_first (φ : Fin n → α → ℝ) (t : ℝ) (x : Fin n → α) :
    (if ∃ k ≤ n, t ≤ |S φ k x| then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (n + 1), (if first φ t k x then (1 : ℝ) else 0) := by
  split_ifs with h
  · obtain ⟨k, hk, hf⟩ := exists_first φ t x h
    have := single_le_sum (f := fun j => if first φ t j x then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (mem_range.mpr (Nat.lt_succ_of_le hk))
    simp only [hf, ↓reduceIte] at this
    exact this
  · exact sum_nonneg fun j _ => by split_ifs <;> norm_num

open Classical in
/-- **The Ottaviani–Skorokhod inequality.** -/
theorem ottaviani (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (a c : ℝ)
    (hc0 : 0 ≤ c)
    (hc : ∀ k ≤ n, c ≤ E r (fun x => if |S φ n x - S φ k x| < a then 1 else 0)) :
    c * E r (fun x => if ∃ k ≤ n, 2 * a ≤ |S φ k x| then 1 else 0) ≤
      E r (fun x => if a < |S φ n x| then 1 else 0) := by
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if first φ (2 * a) k x then 1 else 0
  set C : ℕ → (Fin n → α) → ℝ := fun k x => if |S φ n x - S φ k x| < a then 1 else 0
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hC0 : ∀ k x, 0 ≤ C k x := fun k x => by simp only [C]; split_ifs <;> norm_num
  have hindep : ∀ k, E r (fun x => A k x * C k x) = E r (A k) * E r (C k) := fun k =>
    E_mul_of_disjoint hr1 {i | (i : ℕ) < k} _ _
      (fun x y hxy => by simp only [A, first_congr φ (2 * a) k x y hxy])
      (fun x y hxy => by simp only [C, sub_congr φ k x y hxy])
  -- pointwise: `∑ₖ 1_{A_k} 1_{C_k} ≤ 1_{|S_n| > a}`
  have hpt : ∀ x, ∑ k ∈ range (n + 1), A k x * C k x ≤ if a < |S φ n x| then 1 else 0 := by
    intro x
    split_ifs with h
    · calc ∑ k ∈ range (n + 1), A k x * C k x ≤ ∑ k ∈ range (n + 1), A k x :=
            sum_le_sum fun k _ => by
              have : C k x ≤ 1 := by simp only [C]; split_ifs <;> norm_num
              nlinarith [hA0 k x]
        _ ≤ 1 := sum_first_le_one φ (2 * a) (n + 1) x
    · refine (sum_eq_zero fun k _ => ?_).le
      simp only [A, C]
      split_ifs with h1 h2 <;> try norm_num
      have := abs_sub_abs_le_abs_sub (S φ k x) (S φ n x)
      rw [abs_sub_comm (S φ k x)] at this
      have := h1.1
      push Not at h
      linarith
  calc c * E r (fun x => if ∃ k ≤ n, 2 * a ≤ |S φ k x| then 1 else 0)
      ≤ c * ∑ k ∈ range (n + 1), E r (A k) := by
        gcongr
        rw [← E_sum]
        exact E_mono hr0 fun x => one_le_sum_first φ (2 * a) x
    _ = ∑ k ∈ range (n + 1), E r (A k) * c := by rw [mul_sum]; simp only [mul_comm]
    _ ≤ ∑ k ∈ range (n + 1), E r (A k) * E r (C k) := by
        gcongr with k hk
        · exact E_nonneg hr0 (hA0 k)
        · exact hc k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = E r (fun x => ∑ k ∈ range (n + 1), A k x * C k x) := by
        rw [E_sum]; exact sum_congr rfl fun k _ => (hindep k).symm
    _ ≤ _ := E_mono hr0 hpt

end Ottaviani
