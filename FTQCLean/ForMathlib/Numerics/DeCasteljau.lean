/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The de Casteljau algorithm and Bézier curves

For control points `P₀, P₁, …` in a real vector space, de Casteljau's scheme (`dc`) computes
`b⁰ᵢ = Pᵢ`, `b^{r+1}ᵢ = (1 - t) b^rᵢ + t b^r_{i+1}` by repeated linear interpolation.

* `bern_succ_succ`: the Bernstein recursion `B_{k+1,r+1} = t B_{k,r} + (1 - t) B_{k+1,r}`.
* `dc_eq`: `b^rᵢ = ∑_{k ≤ r} B_{k,r}(t) P_{i+k}` with `B_{k,r}(t) = C(r,k) t^k (1-t)^{r-k}`.
* `bezier_eq`: the Bézier curve `B(t) = b^n₀` is `∑ₖ B_{k,n}(t) Pₖ`.
* `sum_bern`, `bern_nonneg`: on `[0, 1]` the Bernstein polynomials are a partition of unity.
* `bezier_zero`, `bezier_one`: endpoint interpolation `B(0) = P₀`, `B(1) = Pₙ`.
* `bezier_mem_convexHull`: the **convex hull property**.

Only convex combinations are formed, which is why the scheme is numerically stable.

## References

* P. de Casteljau, *Outillages méthodes calcul*, André Citroën (1959).
* G. Farin, *Curves and Surfaces for CAGD*, 5th ed., Morgan Kaufmann (2002), Ch. 4–5.
-/

open Finset

namespace DeCasteljau

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **de Casteljau scheme**: `b⁰ᵢ = Pᵢ`, `b^{r+1}ᵢ = (1 - t) b^rᵢ + t b^r_{i+1}`. -/
def dc (t : ℝ) (P : ℕ → E) : ℕ → ℕ → E
  | 0, i => P i
  | r + 1, i => (1 - t) • dc t P r i + t • dc t P r (i + 1)

/-- The Bernstein basis polynomial `B_{k,r}(t) = C(r,k) t^k (1 - t)^{r-k}`. -/
def bern (r k : ℕ) (t : ℝ) : ℝ := (r.choose k : ℝ) * t ^ k * (1 - t) ^ (r - k)

theorem bern_succ_succ (r k : ℕ) (t : ℝ) :
    bern (r + 1) (k + 1) t = t * bern r k t + (1 - t) * bern r (k + 1) t := by
  unfold bern
  rw [Nat.choose_succ_succ, Nat.cast_add, show r + 1 - (k + 1) = r - k by omega]
  rcases Nat.lt_or_ge k r with h | h
  · rw [show r - k = (r - (k + 1)) + 1 by omega]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < k + 1)]; simp; ring

/-- **The Bernstein form of de Casteljau**: `b^rᵢ = ∑_{k ≤ r} B_{k,r}(t) P_{i+k}`. -/
theorem dc_eq (t : ℝ) (P : ℕ → E) (r i : ℕ) :
    dc t P r i = ∑ k ∈ range (r + 1), bern r k t • P (i + k) := by
  induction r generalizing i with
  | zero => simp [dc, bern]
  | succ r ih =>
    rw [dc, ih, ih, sum_range_succ' _ (r + 1)]
    simp only [bern_succ_succ, add_smul, sum_add_distrib, mul_smul]
    rw [smul_sum, smul_sum, sum_range_succ' (fun k => (1 - t) • bern r k t • P (i + k))]
    have hlast : bern r (r + 1) t = 0 := by simp [bern]
    rw [sum_range_succ (fun k => (1 - t) • bern r (k + 1) t • P (i + (k + 1))), hlast]
    simp only [smul_zero, add_zero, zero_smul]
    have h0 : bern (r + 1) 0 t = (1 - t) * bern r 0 t := by simp [bern, pow_succ]; ring
    rw [h0, mul_smul]
    have hsh : ∀ k, P (i + 1 + k) = P (i + (k + 1)) := fun k => by rw [add_right_comm, add_assoc]
    simp only [hsh]
    abel

/-- The **Bézier curve** with control points `P₀, …, Pₙ`. -/
def bezier (n : ℕ) (P : ℕ → E) (t : ℝ) : E := dc t P n 0

theorem bezier_eq (n : ℕ) (P : ℕ → E) (t : ℝ) :
    bezier n P t = ∑ k ∈ range (n + 1), bern n k t • P k := by
  rw [bezier, dc_eq]; simp

/-- The Bernstein polynomials form a partition of unity. -/
theorem sum_bern (n : ℕ) (t : ℝ) : ∑ k ∈ range (n + 1), bern n k t = 1 := by
  have := (add_pow t (1 - t) n).symm
  rw [add_sub_cancel, one_pow] at this
  rw [← this]
  exact sum_congr rfl fun k _ => by unfold bern; ring

theorem bern_nonneg {n k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bern n k t := by
  unfold bern
  have : 0 ≤ 1 - t := by linarith
  positivity

/-- **Endpoint interpolation**: `B(0) = P₀` and `B(1) = Pₙ`. -/
theorem bezier_zero (n : ℕ) (P : ℕ → E) : bezier n P 0 = P 0 := by
  rw [bezier_eq, sum_eq_single 0]
  · simp [bern]
  · intro k _ hk; simp [bern, zero_pow hk]
  · simp

theorem bezier_one (n : ℕ) (P : ℕ → E) : bezier n P 1 = P n := by
  rw [bezier_eq, sum_eq_single n]
  · simp [bern]
  · intro k hk hkn
    have : 0 < n - k := by have := mem_range.1 hk; omega
    simp [bern, zero_pow this.ne']
  · simp

/-- **The convex hull property**: for `t ∈ [0, 1]` the curve stays in the convex hull of its
control points. -/
theorem bezier_mem_convexHull (n : ℕ) (P : ℕ → E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    bezier n P t ∈ convexHull ℝ (P '' (range (n + 1) : Set ℕ)) := by
  rw [bezier_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ => bern_nonneg h0 h1) (sum_bern n t)
    fun k hk => subset_convexHull ℝ _ ⟨k, hk, rfl⟩

end DeCasteljau
