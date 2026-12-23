/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DoobMaximal

/-!
# Kolmogorov's converse maximal inequality

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent centred summands bounded by
`|φᵢ| ≤ c` under a product law:

**Theorem** (`KolmogorovConverse.converse`). For `λ > 0`,
`Pr[max_{k ≤ n} |S_k| < λ] · 𝔼 S_n² ≤ (λ + c)²`,
i.e. `Pr[max_{k ≤ n} |S_k| ≥ λ] ≥ 1 - (λ + c)² / 𝔼 S_n²`.

**Proof.** Split `Ω` into `B = {max |S_k| < λ}` and the first-passage events `A_k`. On `B`,
`S_n² < λ²`. On `A_k`, `|S_k| < λ + c` (one step past a value below `λ`), and by independence
`𝔼[1_{A_k} S_n²] = 𝔼[1_{A_k} S_k²] + Pr[A_k] 𝔼(S_n - S_k)² ≤ Pr[A_k] ((λ + c)² + 𝔼 S_n²)`.
Summing, `𝔼 S_n² ≤ λ² Pr[B] + (1 - Pr[B]) ((λ + c)² + 𝔼 S_n²)`.
-/

open Finset EfronStein KolmogorovMaximal Etemadi Ottaviani HoffmannJorgensen

namespace KolmogorovConverse

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- `𝔼(S_n - S_k)² = 𝔼 S_n² - 𝔼 S_k²`. -/
theorem E_sq_sub (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (hφ : ∀ i, ∑ c, r c * φ i c = 0)
    (k : ℕ) : E r (fun x => (S φ n x - S φ k x) ^ 2) =
      E r (fun x => S φ n x ^ 2) - E r (fun x => S φ k x ^ 2) := by
  have h0 := E_mul_increment hr1 φ hφ (k := k) (fun x => S φ k x)
    (fun i hi x c => S_update φ hi x c)
  have e : (fun x => S φ n x ^ 2) = fun x =>
      S φ k x ^ 2 + (2 * (S φ k x * (S φ n x - S φ k x)) + (S φ n x - S φ k x) ^ 2) := by
    funext x; ring
  have E_smul : ∀ (c : ℝ) (g : (Fin n → α) → ℝ), E r (fun x => c * g x) = c * E r g :=
    fun c g => by simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e, E_add, E_add, E_smul, h0]
  ring

open Classical in
/-- **Kolmogorov's converse maximal inequality.** -/
theorem converse (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i a, |φ i a| ≤ c) {l : ℝ}
    (hl : 0 < l) :
    E r (fun x => if ∀ k ≤ n, |S φ k x| < l then 1 else 0) * E r (fun x => S φ n x ^ 2) ≤
      (l + c) ^ 2 := by
  set B : (Fin n → α) → ℝ := fun x => if ∀ k ≤ n, |S φ k x| < l then 1 else 0
  set A : ℕ → (Fin n → α) → ℝ := fun k x => if first φ l k x then 1 else 0
  set V := E r (fun x => S φ n x ^ 2)
  have E_smul : ∀ (a : ℝ) (g : (Fin n → α) → ℝ), E r (fun x => a * g x) = a * E r g :=
    fun a g => by simp only [E, mul_sum]; exact sum_congr rfl fun x _ => by ring
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hB0 : ∀ x, 0 ≤ B x := fun x => by simp only [B]; split_ifs <;> norm_num
  -- `B + ∑ₖ A_k = 1` pointwise
  have hpart : ∀ x, B x + ∑ k ∈ range (n + 1), A k x = 1 := by
    intro x
    by_cases h : ∀ k ≤ n, |S φ k x| < l
    · have : ∑ k ∈ range (n + 1), A k x = 0 := sum_eq_zero fun k hk => by
        simp only [A]
        rw [ite_eq_right_iff]
        intro hf
        exact absurd hf.1 (not_le.mpr (h k (Nat.lt_succ_iff.mp (mem_range.mp hk))))
      simp only [B, this, add_zero]; exact ite_eq_left_of_eq_true _ _ (eq_true h)
    · have hex : ∃ k ≤ n, l ≤ |S φ k x| := by
        push Not at h; exact h
      have h1 := one_le_sum_first φ l x
      simp only [hex, ↓reduceIte] at h1
      have h2 := sum_first_le_one φ l (n + 1) x
      simp only [B, h, ↓reduceIte, zero_add]
      exact le_antisymm h2 h1
  -- on `A_k`, `S_k² ≤ (l + c)²`
  have hAk : ∀ k x, A k x * S φ k x ^ 2 ≤ A k x * (l + c) ^ 2 := by
    intro k x
    simp only [A]
    split_ifs with hf
    · rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        have := hf.1; rw [S_zero, abs_zero] at this; linarith
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rcases lt_or_ge m n with hm | hm
        · have h1 := hf.2 m (by omega)
          have h2 := hc ⟨m, hm⟩ (x ⟨m, hm⟩)
          have h3 : |S φ (m + 1) x| ≤ l + c := by
            rw [S_succ φ hm]
            have := abs_add_le (S φ m x) (φ ⟨m, hm⟩ (x ⟨m, hm⟩))
            linarith
          have := sq_le_sq' (by linarith [neg_abs_le (S φ (m + 1) x)])
            (le_trans (le_abs_self _) h3)
          linarith
        · -- beyond `n` the partial sums are frozen at `S_n`, so `A_k` is empty
          exfalso
          have hS : S φ (m + 1) x = S φ m x := by
            simp only [S]
            congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; omega
          have h1 := hf.1
          rw [hS] at h1
          linarith [hf.2 m (by omega)]
    · simp
  -- each piece
  have hpiece : ∀ k, E r (fun x => A k x * S φ n x ^ 2) ≤ E r (A k) * ((l + c) ^ 2 + V) := by
    intro k
    have hdep : ∀ i : Fin n, k ≤ i → ∀ x c',
        A k (Function.update x i c') * S φ k (Function.update x i c') = A k x * S φ k x := by
      intro i hi x c'
      have : first φ l k (Function.update x i c') ↔ first φ l k x :=
        first_congr φ l k _ _ fun j hj => by
          rw [Function.update_of_ne (by intro h; subst h; omega)]
      simp only [A, this, S_update φ hi x c']
    have o := E_mul_increment hr1 φ hφ (k := k) (fun x => A k x * S φ k x) hdep
    have hind := E_mul_of_disjoint hr1 {i | (i : ℕ) < k} (A k)
      (fun x => (S φ n x - S φ k x) ^ 2)
      (fun x y hxy => by simp only [A, first_congr φ l k x y hxy])
      (fun x y hxy => by simp only [sub_congr φ k x y hxy])
    have hsub : E r (fun x => (S φ n x - S φ k x) ^ 2) ≤ V := by
      rw [E_sq_sub hr1 φ hφ k]
      linarith [E_nonneg hr0 (f := fun x => S φ k x ^ 2) fun x => sq_nonneg _]
    have e : (fun x => A k x * S φ n x ^ 2) = fun x => A k x * S φ k x ^ 2 +
        (2 * (A k x * S φ k x * (S φ n x - S φ k x)) +
          A k x * (S φ n x - S φ k x) ^ 2) := by
      funext x; ring
    rw [e, E_add, E_add, E_smul, o, hind]
    have h1' : E r (fun x => A k x * S φ k x ^ 2) ≤ E r (A k) * (l + c) ^ 2 := by
      have : E r (fun x => A k x * (l + c) ^ 2) = E r (A k) * (l + c) ^ 2 := by
        rw [show (fun x => A k x * (l + c) ^ 2) = fun x => (l + c) ^ 2 * A k x by
          funext x; ring, E_smul, mul_comm]
      exact (E_mono hr0 (hAk k)).trans this.le
    have hA : 0 ≤ E r (A k) := E_nonneg hr0 (hA0 k)
    nlinarith
  -- on `B`, `S_n² < l²`
  have hBpt : ∀ x, B x * S φ n x ^ 2 ≤ l ^ 2 * B x := by
    intro x
    simp only [B]
    split_ifs with h
    · have := h n le_rfl
      have := sq_lt_sq' (by linarith [neg_abs_le (S φ n x)]) (lt_of_le_of_lt (le_abs_self _) this)
      linarith
    · simp
  set P := E r B
  have hP0 : 0 ≤ P := E_nonneg hr0 hB0
  have hsumA : ∑ k ∈ range (n + 1), E r (A k) = 1 - P := by
    rw [← E_sum]
    have : (fun x => ∑ k ∈ range (n + 1), A k x) = fun x => 1 + (-1) * B x := by
      funext x; have := hpart x; linarith
    rw [this, E_add, E_const hr1, E_smul]; ring
  have hV : V ≤ l ^ 2 * P + (1 - P) * ((l + c) ^ 2 + V) := by
    have e : V = E r (fun x => B x * S φ n x ^ 2) +
        ∑ k ∈ range (n + 1), E r (fun x => A k x * S φ n x ^ 2) := by
      rw [← E_sum, ← E_add]
      change E r (fun x => S φ n x ^ 2) = _
      congr 1; funext x
      rw [← sum_mul, ← add_mul, hpart x, one_mul]
    have h1 : E r (fun x => B x * S φ n x ^ 2) ≤ l ^ 2 * P := by
      rw [← E_smul]; exact E_mono hr0 hBpt
    have h2 : ∑ k ∈ range (n + 1), E r (fun x => A k x * S φ n x ^ 2) ≤
        (1 - P) * ((l + c) ^ 2 + V) := by
      rw [← hsumA, sum_mul]; exact sum_le_sum fun k _ => hpiece k
    linarith
  have hlc : l ^ 2 ≤ (l + c) ^ 2 := by nlinarith
  nlinarith

end KolmogorovConverse
