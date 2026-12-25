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
`Etemadi.prob_le_of_firstTime` applies with `Pr[D_k] ≤ Pr[M* ≥ t]`.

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
  have h := prob_le_of_firstTime hr0 hr1 (P := fun k x => t ≤ |S φ k x|)
    (D := fun k x => ∃ j, k ≤ j ∧ j ≤ n ∧ 2 * t < |S φ j x - S φ k x|)
    (W := fun x => ∃ k ≤ n, 3 * t + s ≤ |S φ k x|) (X := fun x => ∃ i : Fin n, s ≤ |φ i (x i)|)
    (q := E r (fun x => if ∃ k ≤ n, t ≤ |S φ k x| then 1 else 0))
    (fun k x y hxy => by rw [S_congr φ le_rfl hxy])
    (fun k x y hxy => exists_congr fun j => and_congr_right fun h1 => by
      rw [sub_congr' φ h1 x y hxy])
    (fun k hk => E_mono hr0 fun x => by
      split_ifs with h1 h2 <;> norm_num
      obtain ⟨j, hkj, hjn, hj⟩ := h1
      have := abs_sub (S φ j x) (S φ k x)
      rcases le_or_gt t |S φ j x| with h | h
      · exact h2 ⟨j, hjn, h⟩
      · exact h2 ⟨k, hk, by linarith⟩)
    (fun x ⟨k, hk, h⟩ => ⟨k, hk, by linarith⟩) fun k hkn x ⟨j, hjn, hj⟩ hk hmin => by
      refine or_iff_not_imp_left.2 fun hX => ?_
      push Not at hX hmin
      have hkj : k ≤ j := le_of_not_gt fun hlt => by linarith [hmin j hlt]
      -- `|S_k| < t + s`
      have hSk : |S φ k x| < t + s := by
        rcases k with - | m
        · rw [S_zero, abs_zero]; linarith
        · rw [S_succ φ hkn]
          have := abs_add_le (S φ m x) (φ ⟨m, hkn⟩ (x ⟨m, hkn⟩))
          linarith [hmin m m.lt_succ_self, hX ⟨m, hkn⟩]
      have := abs_sub_abs_le_abs_sub (S φ j x) (S φ k x)
      exact ⟨j, hkj, hjn, by linarith⟩
  linarith

end HoffmannJorgensen
