/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine

/-!
# Rademacher complexity of norm-bounded linear predictors

Let `X₀, …, X_{n-1} ∈ ℝᵈ` be sample points and `W ⊆ ℝᵈ` a finite set of weight vectors with
`‖w‖ ≤ B`. For uniform signs `εᵢ = ±1` (encoded by `x : Fin n → Bool`):

* `LinearRad.score_le` (**Cauchy–Schwarz**): `∑ᵢ εᵢ ⟨w, Xᵢ⟩ = ⟨w, ∑ᵢ εᵢ Xᵢ⟩ ≤ B ‖∑ᵢ εᵢ Xᵢ‖`.
* `LinearRad.sum_norm_le` (**Jensen + Khintchine**): `𝔼 ‖∑ᵢ εᵢ Xᵢ‖ ≤ √(𝔼 ‖∑ᵢ εᵢ Xᵢ‖²)
  = √(∑ᵢ ‖Xᵢ‖²)`.
* `LinearRad.rademacher_le`: `𝔼 max_{w ∈ W} ∑ᵢ εᵢ ⟨w, Xᵢ⟩ ≤ B √(∑ᵢ ‖Xᵢ‖²)`. With `‖Xᵢ‖ ≤ ρ`
  the normalized Rademacher complexity is at most `B ρ / √n`, independent of the dimension.

## References

* S. M. Kakade, K. Sridharan, A. Tewari, *On the complexity of linear prediction*, NIPS 2008.
* S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning*, Lemma 26.10.
-/

open Finset Real Khintchine

namespace LinearRad

variable {n d : ℕ}

/-- The signed sum `V(x) = ∑ᵢ εᵢ Xᵢ ∈ ℝᵈ`. -/
def V (X : Fin n → Fin d → ℝ) (x : Fin n → Bool) (k : Fin d) : ℝ := S (fun i => X i k) x

/-- The correlation `∑ᵢ εᵢ ⟨w, Xᵢ⟩`. -/
def score (X : Fin n → Fin d → ℝ) (x : Fin n → Bool) (w : Fin d → ℝ) : ℝ :=
  ∑ i, sgn (x i) * ∑ k, w k * X i k

theorem score_eq (X : Fin n → Fin d → ℝ) (x : Fin n → Bool) (w : Fin d → ℝ) :
    score X x w = ∑ k, w k * V X x k := by
  simp only [score, V, S, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- **Cauchy–Schwarz.** -/
theorem score_le (X : Fin n → Fin d → ℝ) (x : Fin n → Bool) {w : Fin d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hw : ∑ k, w k ^ 2 ≤ B ^ 2) :
    score X x w ≤ B * √(∑ k, V X x k ^ 2) := by
  rw [score_eq]
  have hcs := sum_mul_sq_le_sq_mul_sq univ w (V X x)
  have h1 : (∑ k, w k * V X x k) ^ 2 ≤ (B * √(∑ k, V X x k ^ 2)) ^ 2 := by
    rw [mul_pow, sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)]
    exact hcs.trans (mul_le_mul_of_nonneg_right hw (sum_nonneg fun k _ => sq_nonneg _))
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

/-- **The second moment of the signed sum.** -/
theorem sum_norm_sq (X : Fin n → Fin d → ℝ) :
    ∑ x, ∑ k, V X x k ^ 2 = 2 ^ n * ∑ i, ∑ k, X i k ^ 2 := by
  rw [sum_comm]
  simp only [V, sum_sq, ← mul_sum]
  rw [sum_comm]

/-- **Jensen.** -/
theorem sum_norm_le (X : Fin n → Fin d → ℝ) :
    ∑ x, √(∑ k, V X x k ^ 2) ≤ 2 ^ n * √(∑ i, ∑ k, X i k ^ 2) := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n → Bool => (1 : ℝ))
    (fun x => √(∑ k, V X x k ^ 2))
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∀ x, √(∑ k, V X x k ^ 2) ^ 2 = ∑ k, V X x k ^ 2 :=
    fun x => sq_sqrt (sum_nonneg fun k _ => sq_nonneg _)
  simp only [hsq, sum_norm_sq] at hcs
  have hrhs : (2 ^ n * √(∑ i, ∑ k, X i k ^ 2)) ^ 2 =
      (2 : ℝ) ^ n * (2 ^ n * ∑ i, ∑ k, X i k ^ 2) := by
    rw [mul_pow, sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun k _ => sq_nonneg _)]
    ring
  push_cast at hcs
  rw [← hrhs] at hcs
  exact abs_le_of_sq_le_sq' hcs (by positivity) |>.2

/-- **Rademacher complexity of bounded linear predictors.** -/
theorem rademacher_le (X : Fin n → Fin d → ℝ) (W : Finset (Fin d → ℝ)) (hW : W.Nonempty)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ w ∈ W, ∑ k, w k ^ 2 ≤ B ^ 2) :
    ∑ x, W.sup' hW (score X x) ≤ 2 ^ n * (B * √(∑ i, ∑ k, X i k ^ 2)) := by
  calc ∑ x, W.sup' hW (score X x) ≤ ∑ x, B * √(∑ k, V X x k ^ 2) :=
        sum_le_sum fun x _ => sup'_le hW _ fun w hwW => score_le X x hB (hw w hwW)
    _ = B * ∑ x, √(∑ k, V X x k ^ 2) := by rw [mul_sum]
    _ ≤ B * (2 ^ n * √(∑ i, ∑ k, X i k ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_norm_le X) hB
    _ = _ := by ring

end LinearRad
