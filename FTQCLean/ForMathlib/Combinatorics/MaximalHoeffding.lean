/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DoobWeak
import FTQCLean.ForMathlib.Combinatorics.BoundedDifferences

/-!
# Hoeffding's maximal inequality

For partial sums `S_k = ∑_{i < k} φᵢ(xᵢ)` of independent centred summands with `|φᵢ| ≤ cᵢ` under
a product law, and `V = ∑ᵢ cᵢ² > 0`:

* `E_exp_S`: the moment generating function factorizes, `𝔼 e^{θ S_j} = ∏_{i < j} 𝔼 e^{θ φᵢ}`;
* `maximal_hoeffding`: `Pr[max_{k ≤ n} S_k ≥ t] ≤ exp(-t² / (2V))` for `t ≥ 0`;
* `maximal_hoeffding_abs`: `Pr[max_{k ≤ n} |S_k| ≥ t] ≤ 2 exp(-t² / (2V))`.

**Proof.** The exponential maximal inequality `DoobWeak.exp_maximal`, the factorization, and
Hoeffding's lemma `𝔼 e^{θ φᵢ} ≤ e^{θ² cᵢ² / 2}` (`BoundedDifferences.sum_exp_le`), at
`θ = t / V`.
-/

open Finset EfronStein KolmogorovMaximal HoffmannJorgensen DoobWeak

namespace MaximalHoeffding

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- The moment generating function of `S_j` factorizes. -/
theorem E_exp_S (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (θ : ℝ) (j : ℕ) (hj : j ≤ n) :
    E r (fun x => Real.exp (θ * S φ j x)) =
      ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), ∑ c, r c * Real.exp (θ * φ i c) := by
  induction j with
  | zero => simp [S_zero, E_const hr1]
  | succ j ih =>
    have hjn : j < n := by omega
    have hfil : univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
        insert ⟨j, hjn⟩ (univ.filter fun i : Fin n => (i : ℕ) < j) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [hfil, prod_insert (by simp), ← ih (by omega)]
    have e : (fun x => Real.exp (θ * S φ (j + 1) x)) = fun x =>
        Real.exp (θ * S φ j x) * (fun c => Real.exp (θ * φ ⟨j, hjn⟩ c)) (x ⟨j, hjn⟩) := by
      funext x; rw [S_succ φ hjn, mul_add, Real.exp_add]
    have := E_mul_coord hr1 ⟨j, hjn⟩ (fun x => Real.exp (θ * S φ j x))
      (fun x c => by rw [S_update φ (show j ≤ ((⟨j, hjn⟩ : Fin n) : ℕ) from le_rfl) x c])
      (fun c => Real.exp (θ * φ ⟨j, hjn⟩ c))
    rw [e]
    exact this.trans (mul_comm _ _)

open Classical in
/-- **Hoeffding's maximal inequality** (one-sided). -/
theorem maximal_hoeffding (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (c : Fin n → ℝ) (hc : ∀ i a, |φ i a| ≤ c i)
    (hV : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    E r (fun x => if ∃ k ≤ n, t ≤ S φ k x then 1 else 0) ≤
      Real.exp (-(t ^ 2 / (2 * ∑ i, c i ^ 2))) := by
  set V := ∑ i, c i ^ 2
  set θ := t / V
  have hθ : 0 ≤ θ := div_nonneg ht hV.le
  have h1 := exp_maximal hr0 hr1 φ hφ t hθ
  rw [E_exp_S hr1 φ θ n le_rfl] at h1
  have hfil : univ.filter (fun i : Fin n => (i : ℕ) < n) = univ := by
    ext i; simp
  rw [hfil] at h1
  have h2 : ∏ i, ∑ a, r a * Real.exp (θ * φ i a) ≤ ∏ i, Real.exp (θ ^ 2 * c i ^ 2 / 2) :=
    prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => mul_nonneg (hr0 a) (Real.exp_pos _).le)
      fun i _ => BoundedDifferences.sum_exp_le hr0 hr1 (hφ i) (hc i) θ
  rw [← Real.exp_sum] at h2
  refine h1.trans ?_
  calc Real.exp (-(θ * t)) * ∏ i, ∑ a, r a * Real.exp (θ * φ i a)
      ≤ Real.exp (-(θ * t)) * Real.exp (∑ i, θ ^ 2 * c i ^ 2 / 2) := by gcongr
    _ = Real.exp (-(t ^ 2 / (2 * V))) := by
        rw [← Real.exp_add]
        congr 1
        rw [← sum_div, ← mul_sum]
        simp only [θ]
        field_simp
        ring

open Classical in
/-- **Hoeffding's maximal inequality** (two-sided). -/
theorem maximal_hoeffding_abs (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (c : Fin n → ℝ) (hc : ∀ i a, |φ i a| ≤ c i)
    (hV : 0 < ∑ i, c i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    E r (fun x => if ∃ k ≤ n, t ≤ |S φ k x| then 1 else 0) ≤
      2 * Real.exp (-(t ^ 2 / (2 * ∑ i, c i ^ 2))) := by
  have h1 := maximal_hoeffding hr0 hr1 φ hφ c hc hV ht
  have h2 := maximal_hoeffding hr0 hr1 (fun i a => -φ i a)
    (fun i => by simp only [mul_neg, sum_neg_distrib, hφ i, neg_zero]) c
    (fun i a => by rw [abs_neg]; exact hc i a) hV ht
  simp only [LevyInequality.S_neg] at h2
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
  have := E_mono hr0 hcov
  rw [E_add] at this
  linarith

end MaximalHoeffding
