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
  have hA0 : ∀ k x, 0 ≤ A k x := fun k x => by simp only [A]; split_ifs <;> norm_num
  have hB0 : ∀ x, 0 ≤ B x := fun x => by simp only [B]; split_ifs <;> norm_num
  -- `B + ∑ₖ A_k = 1` pointwise
  have hpart : ∀ x, B x + ∑ k ∈ range (n + 1), A k x = 1 := by
    intro x
    have h : (∃ k ≤ n, l ≤ |S φ k x|) ↔ ¬∀ k ≤ n, |S φ k x| < l := by push Not; rfl
    rw [show ∑ k ∈ range (n + 1), A k x = if ∃ k ≤ n, l ≤ |S φ k x| then 1 else 0 from
      sum_firstTime n (fun k => l ≤ |S φ k x|) fun _ => not_le]
    simp only [B, h]
    split_ifs <;> norm_num
  have hAdep : ∀ k x y, (∀ i : Fin n, (i : ℕ) < k → x i = y i) → A k x = A k y :=
    fun k x y hxy => by
      have h : first φ l k x ↔ first φ l k y :=
        firstTime_congr (fun _ s => l ≤ |s|) (fun _ s => |s| < l) φ k hxy
      simp only [A, h]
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
      rw [hAdep k _ x fun j hj => Function.update_of_ne (by intro h; subst h; omega) _ _,
        S_update φ hi x c']
    have o := E_mul_increment hr1 φ hφ (k := k) (fun x => A k x * S φ k x) hdep
    have hind := E_mul_of_disjoint hr1 {i | (i : ℕ) < k} (A k)
      (fun x => (S φ n x - S φ k x) ^ 2)
      (hAdep k)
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
