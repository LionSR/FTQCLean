/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.VonMangoldtMertens


/-!
# If `ψ(N)/N` converges, the limit is `1`

Chebyshev's observation: the prime number theorem `ψ(x) ~ x` is the only possible form of an
asymptotic `ψ(x) ~ c x`.

The proof combines Mertens' estimate `∑_{n ≤ N} Λ(n)/n = log N + O(1)` with summation by parts
(`abel`): `∑_{n ≤ N} Λ(n)/n = ψ(N)/(N+1) + ∑_{n ≤ N} ψ(n)/(n(n+1))`. If `ψ(n)/n → c`, the right
side is `c log N + o(log N)`, forcing `c = 1`.

## Main result

* `PsiLimit.limit_eq_one`: `Tendsto (fun N ↦ ψ N / N) atTop (𝓝 c) → c = 1`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped Chebyshev

namespace PsiLimit

/-- `P(N) = ∑_{n ≤ N} Λ(n)`, i.e. `ψ(N)` on the naturals. -/
noncomputable def P (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

lemma psi_nat (N : ℕ) : ψ (N : ℝ) = P N := by rw [Chebyshev.psi, Nat.floor_natCast]; rfl

lemma P_succ (N : ℕ) : P (N + 1) = P N + Λ (N + 1) := by
  rw [P, P, sum_Ioc_succ_top (Nat.zero_le _)]

lemma P_nonneg (N : ℕ) : 0 ≤ P N := by rw [← psi_nat]; exact Chebyshev.psi_nonneg _

lemma P_le (N : ℕ) : P N ≤ 6 * N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [P]
  · rw [← psi_nat]; exact VonMangoldtMertens.psi_le_six N hN

/-- Summation by parts: `∑_{n ≤ N} Λ(n)/n = P(N)/(N+1) + ∑_{n ≤ N} P(n)/(n(n+1))`. -/
lemma abel (N : ℕ) : ∑ n ∈ Ioc 0 N, Λ n / n =
    P N / (N + 1) + ∑ n ∈ Ioc 0 N, P n / (n * (n + 1)) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), sum_Ioc_succ_top (Nat.zero_le _), ih, P_succ]
    push_cast
    field_simp
    ring

/-- `|∑_{n ≤ N} P(n)/(n(n+1)) - log N| ≤ 12`. -/
lemma abs_sum_sub_log_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Ioc 0 N, P n / (n * (n + 1)) - Real.log N| ≤ 12 := by
  have h := VonMangoldtMertens.abs_sum_vonMangoldt_div_sub_log_le N hN
  rw [abel] at h
  have h0 : 0 ≤ P N / (N + 1) := div_nonneg (P_nonneg N) (by positivity)
  have h6 : P N / (N + 1) ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [P_le N]
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

lemma one_div_succ_le (n : ℕ) : (1 : ℝ) / (n + 2) ≤ Real.log (n + 2) - Real.log (n + 1) := by
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (0 : ℝ) < n + 2 := by positivity
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / (n + 2) by positivity)
  rw [Real.log_div h1.ne' h2.ne'] at this
  have e : (n + 1 : ℝ) / (n + 2) - 1 = -(1 / (n + 2)) := by field_simp; ring
  linarith

lemma le_one_div_succ (n : ℕ) : Real.log (n + 2) - Real.log (n + 1) ≤ (1 : ℝ) / (n + 1) := by
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (0 : ℝ) < n + 2 := by positivity
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
  rw [Real.log_div h2.ne' h1.ne'] at this
  have e : (n + 2 : ℝ) / (n + 1) - 1 = 1 / (n + 1) := by field_simp; ring
  linarith

/-- `∑_{n ≤ N} 1/(n+1) ≤ log (N+1)`. -/
lemma sum_le_log (N : ℕ) : ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n + 1) ≤ Real.log (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    have := one_div_succ_le N
    push_cast
    rw [show (N : ℝ) + 1 + 1 = N + 2 by ring]
    linarith

/-- `log (N+2) - log 2 ≤ ∑_{n ≤ N} 1/(n+1)`. -/
lemma log_le_sum (N : ℕ) : Real.log (N + 2) - Real.log 2 ≤ ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    have := le_one_div_succ (N + 1)
    push_cast at this ⊢
    rw [show (N : ℝ) + 1 + 2 = N + 1 + 1 + 1 by ring] at this
    rw [show (N : ℝ) + 1 + 2 = N + 1 + 1 + 1 by ring]
    rw [show (N : ℝ) + 2 = N + 1 + 1 by ring] at ih
    linarith

lemma split (f : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) :
    ∑ n ∈ Ioc 0 N, f n = ∑ n ∈ Ioc 0 M, f n + ∑ n ∈ Ioc M N, f n :=
  (sum_Ioc_consecutive f (Nat.zero_le M) h).symm

lemma term_eq (n : ℕ) : P n / (n * (n + 1)) = P n / n * (1 / (n + 1)) := by
  rw [mul_one_div, div_div]

/-- If `δ log N ≤ K` for all large `N`, then `δ ≤ 0`. -/
lemma not_bounded {δ K : ℝ} (hδ : 0 < δ) (M : ℕ)
    (h : ∀ N : ℕ, M ≤ N → 1 ≤ N → δ * Real.log N ≤ K) : False := by
  set N := max (max M 1) ⌈Real.exp (K / δ + 1)⌉₊
  have hM : M ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1 : 1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hexp : Real.exp (K / δ + 1) ≤ N :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  have hlog : K / δ + 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast h1)]; exact hexp
  have := h N hM h1
  have e : δ * (K / δ) = K := by field_simp
  nlinarith

/-- **Chebyshev**: if `ψ(N)/N` converges, then its limit is `1`. -/
theorem limit_eq_one {c : ℝ} (h : Tendsto (fun N : ℕ => ψ (N : ℝ) / N) atTop (𝓝 c)) :
    c = 1 := by
  simp_rw [psi_nat] at h
  have hc0 : 0 ≤ c := ge_of_tendsto' h fun N => div_nonneg (P_nonneg N) (Nat.cast_nonneg _)
  have hw : ∀ n : ℕ, (0 : ℝ) ≤ 1 / (n + 1) := fun n => by positivity
  have hf0 : ∀ n : ℕ, 0 ≤ P n / (n * (n + 1)) := fun n => div_nonneg (P_nonneg n) (by positivity)
  by_contra hc
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · -- `c < 1`
    set δ := (1 - c) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (by linarith : c < c + δ)))
    refine not_bounded hδ M
      (K := ∑ n ∈ Ioc 0 M, P n / (n * (n + 1)) + (c + δ) + 12) fun N hMN hN => ?_
    have hs := abs_sum_sub_log_le N hN
    rw [abs_le] at hs
    have hup : ∑ n ∈ Ioc M N, P n / (n * (n + 1)) ≤ (c + δ) * ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n + 1) := by
      calc ∑ n ∈ Ioc M N, P n / (n * (n + 1)) ≤ ∑ n ∈ Ioc M N, (c + δ) * (1 / (n + 1)) :=
            sum_le_sum fun n hn => by
              rw [term_eq]
              exact mul_le_mul_of_nonneg_right (hM n (mem_Ioc.mp hn).1.le).le (hw n)
        _ = (c + δ) * ∑ n ∈ Ioc M N, (1 : ℝ) / (n + 1) := by rw [mul_sum]
        _ ≤ (c + δ) * ∑ n ∈ Ioc 0 N, (1 : ℝ) / (n + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [split _ hMN]
            linarith [sum_nonneg fun n (_ : n ∈ Ioc 0 M) => hw n]
    have hl := sum_le_log N
    have hlog2 : Real.log (N + 1) ≤ Real.log N + 1 := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have := Real.log_le_log (by positivity) (show (N : ℝ) + 1 ≤ N * 2 by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith)
      rw [Real.log_mul hN0.ne' (by norm_num)] at this
      linarith [Real.log_two_lt_d9]
    rw [split _ hMN] at hs
    have hcδ : 0 ≤ c + δ := by linarith
    have e : 1 - c - δ = δ := by simp only [δ]; ring
    have := mul_le_mul_of_nonneg_left (hl.trans hlog2) hcδ
    have e2 : δ * Real.log N = Real.log N - (c + δ) * Real.log N := by rw [← e]; ring
    linarith [hs.1, hs.2]
  · -- `c > 1`
    set δ := (c - 1) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds (by linarith : c - δ < c)))
    refine not_bounded hδ M
      (K := 12 + (c - δ) * (Real.log 2 + Real.log (M + 1))) fun N hMN hN => ?_
    have hs := abs_sum_sub_log_le N hN
    rw [abs_le] at hs
    have hlo : (c - δ) * ∑ n ∈ Ioc M N, (1 : ℝ) / (n + 1) ≤ ∑ n ∈ Ioc M N, P n / (n * (n + 1)) := by
      rw [mul_sum]
      exact sum_le_sum fun n hn => by
        rw [term_eq]
        exact mul_le_mul_of_nonneg_right (hM n (mem_Ioc.mp hn).1.le).le (hw n)
    have hsplit := split (fun n : ℕ => (1 : ℝ) / (n + 1)) hMN
    have hl := log_le_sum N
    have hl2 : Real.log N ≤ Real.log (N + 2) :=
      Real.log_le_log (by exact_mod_cast hN) (by linarith)
    have hlogM := sum_le_log M
    have hA0 : 0 ≤ ∑ n ∈ Ioc 0 M, P n / (n * (n + 1)) := sum_nonneg fun n _ => hf0 n
    rw [split _ hMN] at hs
    have hcδ : 0 ≤ c - δ := by simp only [δ]; linarith
    have e : c - δ - 1 = δ := by simp only [δ]; ring
    have h3 : (c - δ) * (Real.log N - Real.log 2 - Real.log (M + 1)) ≤
        (c - δ) * ∑ n ∈ Ioc M N, (1 : ℝ) / (n + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hcδ
    have e2 : δ * Real.log N = (c - δ) * Real.log N - Real.log N := by rw [← e]; ring
    linarith [hs.1, hs.2]

end PsiLimit
