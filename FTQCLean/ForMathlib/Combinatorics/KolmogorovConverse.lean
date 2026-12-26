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
  -- `B + ∑ₖ A_k = 1` pointwise
  have hpart : ∀ x, B x + ∑ k ∈ range (n + 1), A k x = 1 := fun x => by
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
  have hstep : ∀ k x, |S φ (k + 1) x| ≤ |S φ k x| + c := fun k x => by
    rcases lt_or_ge k n with hk | hk
    · rw [S_succ φ hk]
      exact (abs_add_le _ _).trans (add_le_add_right (hc _ _) _)
    · have : S φ (k + 1) x = S φ k x := by
        simp only [S]
        congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; omega
      rw [this]
      exact le_add_of_nonneg_right hc0
  -- on `A_k`, `|S_k| ≤ |S_{k-1}| + c ≤ l + c`
  have hAk : ∀ k x, A k x * S φ k x ^ 2 ≤ (l + c) ^ 2 * A k x := fun k x => by
    simp only [A]
    split_ifs with hf
    · rw [one_mul, mul_one, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rcases k with _ | m
      · exact absurd hf.1 (by simp [S_zero, hl])
      · linarith [hstep m x, hf.2 m m.lt_succ_self]
    · simp
  -- `E A_k S_n² = E A_k S_k² + E A_k E (S_n - S_k)²`, since the cross term vanishes
  have hpiece : ∀ k, E r (fun x => A k x * S φ n x ^ 2) ≤ E r (A k) * ((l + c) ^ 2 + V) := by
    intro k
    have o := E_mul_increment hr1 φ hφ (k := k) (fun x => A k x * S φ k x) fun i hi x c' => by
      rw [hAdep k _ x fun j hj => Function.update_of_ne (by rintro rfl; omega) _ _,
        S_update φ hi x c']
    have hind := E_mul_of_disjoint hr1 {i | (i : ℕ) < k} (A k)
      (fun x => (S φ n x - S φ k x) ^ 2) (hAdep k)
      (fun x y hxy => by simp only [sub_congr φ k x y hxy])
    have hsub : E r (fun x => (S φ n x - S φ k x) ^ 2) ≤ V := by
      rw [E_sq_sub hr1 φ hφ k]
      exact sub_le_self _ (E_nonneg hr0 fun x => sq_nonneg _)
    have hA : 0 ≤ E r (A k) := E_nonneg hr0 fun x => by simp only [A]; split_ifs <;> norm_num
    rw [show (fun x => A k x * S φ n x ^ 2) = fun x => A k x * S φ k x ^ 2 +
        (2 * (A k x * S φ k x * (S φ n x - S φ k x)) + A k x * (S φ n x - S φ k x) ^ 2) by
      funext x; ring, E_add, E_add, E_smul, o, hind]
    linarith [(E_mono hr0 (hAk k)).trans_eq (E_smul _ _), mul_le_mul_of_nonneg_left hsub hA]
  -- on `B`, `S_n² < l²`
  have hB : E r (fun x => B x * S φ n x ^ 2) ≤ l ^ 2 * E r B := by
    rw [← E_smul]
    refine E_mono hr0 fun x => ?_
    simp only [B]
    split_ifs with h
    · rw [one_mul, mul_one, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h n le_rfl).le 2
    · simp
  have hsumA : ∑ k ∈ range (n + 1), E r (A k) = 1 - E r B := by
    rw [← E_sum, eq_sub_iff_add_eq', ← E_add]
    exact (congrArg (E r) (funext hpart)).trans (E_const hr1 1)
  have hV : V = E r (fun x => B x * S φ n x ^ 2) +
      ∑ k ∈ range (n + 1), E r (fun x => A k x * S φ n x ^ 2) := by
    rw [← E_sum, ← E_add]
    refine congrArg (E r) (funext fun x => ?_)
    rw [← sum_mul, ← add_mul, hpart x, one_mul]
  have hA := sum_le_sum fun k (_ : k ∈ range (n + 1)) => hpiece k
  rw [← sum_mul, hsumA] at hA
  have hP0 : 0 ≤ E r B := E_nonneg hr0 fun x => by simp only [B]; split_ifs <;> norm_num
  have hlc : l ^ 2 ≤ (l + c) ^ 2 := by nlinarith
  nlinarith

end KolmogorovConverse
