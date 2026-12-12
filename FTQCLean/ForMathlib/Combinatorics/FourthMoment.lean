/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.HajekRenyi
import FTQCLean.ForMathlib.Combinatorics.DoobWeak

/-!
# The fourth moment of a sum of independent centred variables

For partial sums `S_j = ∑_{i < j} φᵢ(xᵢ)` of independent centred summands under a product law,
with variances `vᵢ = 𝔼 φᵢ²` and fourth moments `μᵢ = 𝔼 φᵢ⁴`:

* `E_S`: `𝔼 S_j = 0`;
* `E_pow_four_succ`: `𝔼 S_{j+1}⁴ = 𝔼 S_j⁴ + 6 𝔼 S_j² · v_j + μ_j`;
* `E_pow_four_le`: `𝔼 S_j⁴ ≤ ∑_{i < j} μᵢ + 3 (∑_{i < j} vᵢ)²`;
* `prob_abs_ge_le`: the fourth-moment tail bound
  `t⁴ Pr[|S_n| ≥ t] ≤ ∑ᵢ μᵢ + 3 (∑ᵢ vᵢ)²`.

This is the moment bound behind Cantelli's proof of the strong law of large numbers: for
bounded i.i.d. summands the right side is `O(n²)`, so `Pr[|S_n| ≥ ε n] = O(n⁻²)` is summable.
-/

open Finset EfronStein KolmogorovMaximal HoffmannJorgensen HajekRenyi DoobWeak

namespace FourthMoment

variable {α : Type*} [Fintype α] {r : α → ℝ} {n : ℕ}

/-- The fourth moment of the `i`-th summand. -/
def μ (r : α → ℝ) (φ : Fin n → α → ℝ) (i : Fin n) : ℝ := ∑ c, r c * φ i c ^ 4

theorem E_S (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ) (hφ : ∀ i, ∑ c, r c * φ i c = 0)
    (j : ℕ) : E r (fun x => S φ j x) = 0 := by
  simp only [S]
  rw [E_sum]
  refine sum_eq_zero fun i _ => ?_
  have := KolmogorovMaximal.E_mul_coord hr1 i (fun _ => (1 : ℝ)) (fun _ _ => rfl) (φ i)
  simp only [one_mul] at this
  rw [this, hφ, mul_zero]

/-- The fourth-moment recursion. -/
theorem E_pow_four_succ (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {j : ℕ} (hjn : j < n) :
    E r (fun x => S φ (j + 1) x ^ 4) = E r (fun x => S φ j x ^ 4) +
      6 * E r (fun x => S φ j x ^ 2) * v r φ ⟨j, hjn⟩ + μ r φ ⟨j, hjn⟩ := by
  set i : Fin n := ⟨j, hjn⟩
  have hinv : ∀ (m : ℕ) (x : Fin n → α) (c : α),
      S φ j (Function.update x i c) ^ m = S φ j x ^ m := fun m x c => by
    rw [S_update φ (show j ≤ (i : ℕ) from le_rfl) x c]
  have key : ∀ (a : ℝ) (m p : ℕ), E r (fun x => a * S φ j x ^ m * φ i (x i) ^ p) =
      a * E r (fun x => S φ j x ^ m) * ∑ c, r c * φ i c ^ p := by
    intro a m p
    have := KolmogorovMaximal.E_mul_coord hr1 i (fun x => a * S φ j x ^ m)
      (fun x c => by simp only [hinv]) (fun c => φ i c ^ p)
    rw [this, E_smul]
  have e : (fun x => S φ (j + 1) x ^ 4) = fun x =>
      1 * S φ j x ^ 4 * φ i (x i) ^ 0 + (4 * S φ j x ^ 3 * φ i (x i) ^ 1 +
        (6 * S φ j x ^ 2 * φ i (x i) ^ 2 + (4 * S φ j x ^ 1 * φ i (x i) ^ 3 +
          1 * S φ j x ^ 0 * φ i (x i) ^ 4))) := by
    funext x; rw [S_succ φ hjn]; ring
  rw [e, E_add, E_add, E_add, E_add, key, key, key, key, key]
  simp only [pow_zero, mul_one, pow_one, hφ, mul_zero, zero_add, one_mul]
  have h0 : E r (fun x => S φ j x) = 0 := E_S hr1 φ hφ j
  rw [h0, E_const hr1, hr1]
  simp only [v, μ, i]
  ring

/-- **Fourth-moment bound**: `𝔼 S_j⁴ ≤ ∑_{i < j} μᵢ + 3 (∑_{i < j} vᵢ)²`. -/
theorem E_pow_four_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) (j : ℕ) (hj : j ≤ n) :
    E r (fun x => S φ j x ^ 4) ≤
      ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), μ r φ i +
        3 * (∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), v r φ i) ^ 2 := by
  induction j with
  | zero => simp [S_zero, E]
  | succ j ih =>
    have hjn : j < n := by omega
    have hfil : univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
        insert ⟨j, hjn⟩ (univ.filter fun i : Fin n => (i : ℕ) < j) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [E_pow_four_succ hr1 φ hφ hjn, hfil, sum_insert (by simp), sum_insert (by simp),
      E_sq_S hr1 φ hφ j (by omega)]
    have := ih (by omega)
    have hv : 0 ≤ v r φ ⟨j, hjn⟩ := sum_nonneg fun c _ => mul_nonneg (hr0 c) (sq_nonneg _)
    nlinarith [sq_nonneg (v r φ ⟨j, hjn⟩)]

open Classical in
/-- **Fourth-moment tail bound**: `t⁴ Pr[|S_n| ≥ t] ≤ ∑ᵢ μᵢ + 3 (∑ᵢ vᵢ)²`. -/
theorem prob_abs_ge_le (hr0 : ∀ c, 0 ≤ r c) (hr1 : ∑ c, r c = 1) (φ : Fin n → α → ℝ)
    (hφ : ∀ i, ∑ c, r c * φ i c = 0) {t : ℝ} (ht : 0 ≤ t) :
    t ^ 4 * E r (fun x => if t ≤ |S φ n x| then 1 else 0) ≤
      ∑ i, μ r φ i + 3 * (∑ i, v r φ i) ^ 2 := by
  have h := E_pow_four_le hr0 hr1 φ hφ n le_rfl
  have hfil : univ.filter (fun i : Fin n => (i : ℕ) < n) = univ := by ext i; simp
  rw [hfil] at h
  refine le_trans ?_ h
  rw [← E_smul]
  refine E_mono hr0 fun x => ?_
  split_ifs with hx
  · have : t ^ 4 ≤ |S φ n x| ^ 4 := pow_le_pow_left₀ ht hx 4
    rw [show |S φ n x| ^ 4 = S φ n x ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at this
    linarith
  · simp only [mul_zero]; positivity

end FourthMoment
