/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Ottaviani

/-!
# The Hoffmann-Jørgensen inequality

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent summands under a product law, with
`M* = max_{k ≤ n} |S_k|` and `X* = max_i |φᵢ(xᵢ)|`:

**Theorem** (`HoffmannJorgensen.hoffmann_jorgensen`; Hoffmann-Jørgensen 1974). For `t > 0`
and `s ≥ 0`,
`Pr[M* ≥ 3t + s] ≤ Pr[M* ≥ t]² + Pr[X* ≥ s]`.

**Proof.** Let `A_k` be the first time `|S_k| ≥ t`. If `M* ≥ 3t + s` and `X* < s`, then for the
first-passage time `k` we have `|S_k| < t + s` and some `j ≥ k` has `|S_j - S_k| > 2t`. The event
`D_k = {∃ j ≥ k, |S_j - S_k| > 2t}` depends only on the coordinates `≥ k`, so
`Pr[A_k ∩ D_k] = Pr[A_k] Pr[D_k] ≤ Pr[A_k] Pr[M* ≥ t]`, and `∑ₖ Pr[A_k] ≤ Pr[M* ≥ t]`.

## References
* J. Hoffmann-Jørgensen, *Sums of independent Banach space valued random variables*,
  Studia Math. 52 (1974).
-/

open Finset EfronStein KolmogorovMaximal Etemadi Ottaviani

namespace HoffmannJorgensen

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

omit [Fintype α] in
/-- `S_{k+1} = S_k + φ_k(x_k)`. -/
theorem S_succ (φ : Fin n → α → ℝ) {k : ℕ} (hk : k < n) (x : Fin n → α) :
    S φ (k + 1) x = S φ k x + φ ⟨k, hk⟩ (x ⟨k, hk⟩) := by
  simp only [S]
  have : univ.filter (fun i : Fin n => (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun i : Fin n => (i : ℕ) < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

omit [Fintype α] in
theorem S_zero (φ : Fin n → α → ℝ) (x : Fin n → α) : S φ 0 x = 0 := by
  simp [S]

omit [Fintype α] in
/-- For `k ≤ j`, `S_j - S_k` depends only on the coordinates `≥ k`. -/
theorem sub_congr' (φ : Fin n → α → ℝ) {k j : ℕ} (hkj : k ≤ j) (x y : Fin n → α)
    (hxy : ∀ i : Fin n, ¬ (i : ℕ) < k → x i = y i) :
    S φ j x - S φ k x = S φ j y - S φ k y := by
  have h1 := sub_congr φ k x y hxy
  have h2 := sub_congr φ j x y fun i hi => hxy i (by omega)
  linarith

open Classical in
/-- **The Hoffmann-Jørgensen inequality.** -/
theorem hoffmann_jorgensen (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    E r (fun x => if ∃ k ≤ n, 3 * t + s ≤ |S φ k x| then 1 else 0) ≤
      E r (fun x => if ∃ k ≤ n, t ≤ |S φ k x| then 1 else 0) ^ 2 +
        E r (fun x => if ∃ i : Fin n, s ≤ |φ i (x i)| then 1 else 0) := by
  set P := E r (fun x => if ∃ k ≤ n, t ≤ |S φ k x| then (1 : ℝ) else 0)
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if first φ t k x then 1 else 0
  set D : ℕ → (Fin n → α) → ℝ := fun k x =>
    if ∃ j, k ≤ j ∧ j ≤ n ∧ 2 * t < |S φ j x - S φ k x| then 1 else 0
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hD0 : ∀ k x, 0 ≤ D k x := fun k x => by simp only [D]; split_ifs <;> norm_num
  have hindep : ∀ k, E r (fun x => A k x * D k x) = E r (A k) * E r (D k) := fun k =>
    E_mul_of_disjoint hr1 {i | (i : ℕ) < k} _ _
      (fun x y hxy => by simp only [A, first_congr φ t k x y hxy])
      (fun x y hxy => by
        simp only [D]
        congr 1
        exact propext ⟨fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, by rwa [← sub_congr' φ h1 x y hxy]⟩,
          fun ⟨j, h1, h2, h3⟩ => ⟨j, h1, h2, by rwa [sub_congr' φ h1 x y hxy]⟩⟩)
  -- `Pr[D_k] ≤ Pr[M* ≥ t]`
  have hD : ∀ k ≤ n, E r (D k) ≤ P := by
    intro k hk
    refine E_mono hr0 fun x => ?_
    simp only [D]
    split_ifs with h1 h2 <;> try norm_num
    exfalso
    obtain ⟨j, hkj, hjn, hj⟩ := h1
    have := abs_sub (S φ j x) (S φ k x)
    rcases le_or_gt t |S φ j x| with h | h
    · exact h2 ⟨j, hjn, h⟩
    · exact h2 ⟨k, hk, by linarith⟩
  -- `∑ₖ 1_{A_k} ≤ 1_{M* ≥ t}`
  have hAsum : ∀ x, ∑ k ∈ range (n + 1), A k x ≤
      if ∃ k ≤ n, t ≤ |S φ k x| then 1 else 0 := by
    intro x
    split_ifs with h
    · exact sum_first_le_one φ t (n + 1) x
    · refine (sum_eq_zero fun k hk => ?_).le
      simp only [A]
      rw [ite_eq_right_iff]
      intro hf
      exact absurd ⟨k, Nat.lt_succ_iff.mp (mem_range.mp hk), hf.1⟩ h
  -- the pointwise covering
  have hcover : ∀ x, (if ∃ k ≤ n, 3 * t + s ≤ |S φ k x| then (1 : ℝ) else 0) ≤
      (if ∃ i : Fin n, s ≤ |φ i (x i)| then 1 else 0) +
        ∑ k ∈ range (n + 1), A k x * D k x := by
    intro x
    have hsum0 : 0 ≤ ∑ k ∈ range (n + 1), A k x * D k x :=
      sum_nonneg fun k _ => mul_nonneg (hA0 k x) (hD0 k x)
    by_cases hX : ∃ i : Fin n, s ≤ |φ i (x i)|
    · simp only [hX, ↓reduceIte]; split_ifs <;> linarith
    · simp only [hX, ↓reduceIte, zero_add]
      split_ifs with h
      · obtain ⟨j, hjn, hj⟩ := h
        push Not at hX
        have hex : ∃ k ≤ n, t ≤ |S φ k x| := ⟨j, hjn, by linarith⟩
        obtain ⟨k, hkn, hf⟩ := exists_first φ t x hex
        have hkj : k ≤ j := by
          by_contra hlt
          push Not at hlt
          exact absurd (le_trans (by linarith) hj) (not_le.mpr (hf.2 j hlt))
        -- `|S_k| < t + s`
        have hSk : |S φ k x| < t + s := by
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; have := hf.1; rw [S_zero, abs_zero] at this; linarith
          · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            have hm : m < n := by omega
            rw [S_succ φ hm]
            have h1 := hf.2 m (by omega)
            have h2 := hX ⟨m, hm⟩
            have := abs_add_le (S φ m x) (φ ⟨m, hm⟩ (x ⟨m, hm⟩))
            linarith
        have hDk : D k x = 1 := by
          simp only [D]
          refine ite_eq_left_of_eq_true _ _ (eq_true ⟨j, hkj, hjn, ?_⟩)
          have := abs_sub_abs_le_abs_sub (S φ j x) (S φ k x)
          linarith
        have hAk : A k x = 1 := by
          simp only [A]; exact ite_eq_left_of_eq_true _ _ (eq_true hf)
        have := single_le_sum (f := fun j => A j x * D j x)
          (fun j _ => mul_nonneg (hA0 j x) (hD0 j x)) (mem_range.mpr (Nat.lt_succ_of_le hkn))
        calc (1 : ℝ) = A k x * D k x := by rw [hAk, hDk, one_mul]
          _ ≤ _ := this
      · exact hsum0
  have hP0 : 0 ≤ P := E_nonneg hr0 fun x => by split_ifs <;> norm_num
  calc E r (fun x => if ∃ k ≤ n, 3 * t + s ≤ |S φ k x| then 1 else 0)
      ≤ E r (fun x => (if ∃ i : Fin n, s ≤ |φ i (x i)| then 1 else 0) +
          ∑ k ∈ range (n + 1), A k x * D k x) := E_mono hr0 hcover
    _ = E r (fun x => if ∃ i : Fin n, s ≤ |φ i (x i)| then 1 else 0) +
          ∑ k ∈ range (n + 1), E r (A k) * E r (D k) := by
        rw [E_add, E_sum]; congr 1; exact sum_congr rfl fun k _ => hindep k
    _ ≤ E r (fun x => if ∃ i : Fin n, s ≤ |φ i (x i)| then 1 else 0) +
          ∑ k ∈ range (n + 1), E r (A k) * P := by
        gcongr with k hk
        · exact E_nonneg hr0 (hA0 k)
        · exact hD k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    _ = E r (fun x => if ∃ i : Fin n, s ≤ |φ i (x i)| then 1 else 0) +
          (∑ k ∈ range (n + 1), E r (A k)) * P := by rw [sum_mul]
    _ ≤ E r (fun x => if ∃ i : Fin n, s ≤ |φ i (x i)| then 1 else 0) + P * P := by
        gcongr
        rw [← E_sum]; exact E_mono hr0 hAsum
    _ = _ := by ring

end HoffmannJorgensen
