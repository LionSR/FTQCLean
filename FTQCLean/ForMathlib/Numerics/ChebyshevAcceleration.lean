/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.RichardsonIteration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev acceleration

**Scalar part** (`exists_poly`).  For `0 < m < M` and every `k`, there is a real polynomial
`q` of degree at most `k` with `q(0) = 1` and

  `|q(λ)| ≤ 2 ((√M - √m)/(√M + √m))^k`  for all `λ ∈ [m, M]`,

namely the shifted and normalised Chebyshev polynomial
`q(λ) = T_k((M + m - 2λ)/(M - m)) / T_k((M + m)/(M - m))`.  The bound comes from
`T_k(cosh θ) = cosh(kθ) ≥ e^{kθ}/2` with `e^θ = (√M + √m)/(√M - √m)`.

**Operator part.**  For self-adjoint `T` with eigenvalues `λⱼ`, a polynomial acts on
eigencoordinates by `q(λⱼ)` (`coord_polyApply`), so `‖q(T) x‖ ≤ max_j |q(λⱼ)| ‖x‖`
(`norm_polyApply_le`).  Hence, if the spectrum lies in `[m, M]`, `k` steps of a polynomial
iteration (Chebyshev semi-iteration) reduce the error by `2 ((√κ - 1)/(√κ + 1))^k`, with
`κ = M/m` (`chebyshev_acceleration`).  Compare the rate `(κ - 1)/(κ + 1)` per step of
Richardson iteration (`RichardsonIteration`).  This is also the classical bound for the
conjugate gradient method, which is optimal over all such polynomials.

## References

* G. H. Golub and R. S. Varga, *Chebyshev semi-iterative methods...*, Numer. Math. 3 (1961).
* Y. Saad, *Iterative Methods for Sparse Linear Systems* (2nd ed., 2003), §6.11.
-/

open RCLike Module Finset CourantFischer Polynomial Polynomial.Chebyshev Real

namespace ChebyshevAcceleration

/-- `T_k(σ) ≥ r^k / 2` at `σ = (r + r⁻¹)/2`, `r ≥ 1`. -/
lemma T_ge {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    r ^ k / 2 ≤ (T ℝ k).eval ((r + r⁻¹) / 2) := by
  have hr0 : 0 < r := by linarith
  have hc : cosh (log r) = (r + r⁻¹) / 2 := by
    rw [cosh_eq, exp_neg, exp_log hr0]
  rw [← hc, T_real_cosh]
  have : r ^ k = exp ((k : ℤ) * log r) := by
    rw [← log_rpow hr0, exp_log (by positivity)]
    push_cast
    exact (rpow_natCast r k).symm
  rw [this, cosh_eq]
  have := exp_pos (-(((k : ℤ) : ℝ) * log r))
  linarith

/-- **Chebyshev polynomial bound.** -/
theorem exists_poly {m M : ℝ} (hm : 0 < m) (hmM : m < M) (k : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧ q.eval 0 = 1 ∧ ∀ l, m ≤ l → l ≤ M →
      |q.eval l| ≤ 2 * ((√M - √m) / (√M + √m)) ^ k := by
  have hsm : 0 < √m := sqrt_pos.2 hm
  have hsM : √m < √M := sqrt_lt_sqrt hm.le hmM
  have hd : 0 < √M - √m := by linarith
  have hD : 0 < M - m := by linarith
  set r := (√M + √m) / (√M - √m)
  have hr : 1 ≤ r := by rw [le_div_iff₀ hd]; linarith
  set σ := (M + m) / (M - m)
  have hσ : (r + r⁻¹) / 2 = σ := by
    have hMm : M - m = (√M + √m) * (√M - √m) := by
      rw [show (√M + √m) * (√M - √m) = √M ^ 2 - √m ^ 2 by ring, sq_sqrt (by linarith),
        sq_sqrt hm.le]
    simp only [r, σ, inv_div]
    rw [hMm]
    field_simp
    rw [show M + m = √M ^ 2 + √m ^ 2 by rw [sq_sqrt (by linarith), sq_sqrt hm.le]]
    ring
  set Tσ := (T ℝ k).eval σ
  have hTσ : r ^ k / 2 ≤ Tσ := by
    have := T_ge hr k
    rwa [hσ] at this
  have hTσ0 : 0 < Tσ := lt_of_lt_of_le (by positivity) hTσ
  set q : ℝ[X] := C (1 / Tσ) * (T ℝ k).comp (C σ - C (2 / (M - m)) * X)
  refine ⟨q, ?_, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_)
    rw [natDegree_T, Int.natAbs_natCast]
    have : (C σ - C (2 / (M - m)) * X).natDegree ≤ 1 := by compute_degree
    calc k * (C σ - C (2 / (M - m)) * X).natDegree ≤ k * 1 := Nat.mul_le_mul_left _ this
      _ = k := mul_one k
  · simp only [q, eval_mul, eval_C, eval_comp, eval_sub, eval_X, mul_zero, sub_zero]
    field_simp
    rfl
  · intro l hl1 hl2
    simp only [q, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
    have hy : |σ - 2 / (M - m) * l| ≤ 1 := by
      rw [abs_le]
      constructor
      · rw [show σ - 2 / (M - m) * l = (M + m - 2 * l) / (M - m) by simp only [σ]; field_simp,
          le_div_iff₀ hD]
        linarith
      · rw [show σ - 2 / (M - m) * l = (M + m - 2 * l) / (M - m) by simp only [σ]; field_simp,
          div_le_iff₀ hD]
        linarith
    have hT1 := abs_eval_T_real_le_one (k : ℤ) hy
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Tσ)]
    calc 1 / Tσ * |(T ℝ k).eval (σ - 2 / (M - m) * l)| ≤ 1 / Tσ * 1 :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = 1 / Tσ := mul_one _
      _ ≤ 1 / (r ^ k / 2) := one_div_le_one_div_of_le (by positivity) hTσ
      _ = 2 * ((√M - √m) / (√M + √m)) ^ k := by
          simp only [r]
          rw [div_pow, div_pow]
          field_simp

section Operator

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- A real polynomial applied to an operator. -/
noncomputable def polyApply (q : ℝ[X]) (T : E →ₗ[𝕜] E) (x : E) : E :=
  ∑ i ∈ range (q.natDegree + 1), (q.coeff i : 𝕜) • (T ^ i) x

lemma coord_sum {ι : Type*} (s : Finset ι) (f : ι → E) (j : Fin n) :
    coord hn hT (∑ i ∈ s, f i) j = ∑ i ∈ s, coord hn hT (f i) j := by
  simp only [coord, map_sum, WithLp.ofLp_sum, Finset.sum_apply]

lemma coord_smul (c : 𝕜) (x : E) (j : Fin n) : coord hn hT (c • x) j = c * coord hn hT x j := by
  simp [coord]

lemma coord_pow (i : ℕ) (x : E) (j : Fin n) :
    coord hn hT ((T ^ i) x) j = ((hT.eigenvalues hn j : ℝ) : 𝕜) ^ i * coord hn hT x j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, RichardsonIteration.coord_apply, ih]
    ring

/-- A polynomial acts on eigencoordinates by evaluation at the eigenvalue. -/
lemma coord_polyApply (q : ℝ[X]) (x : E) (j : Fin n) :
    coord hn hT (polyApply q T x) j =
      ((q.eval (hT.eigenvalues hn j) : ℝ) : 𝕜) * coord hn hT x j := by
  rw [polyApply, coord_sum]
  simp only [coord_smul, coord_pow hn hT, eval_eq_sum_range, ofReal_sum, ofReal_mul, ofReal_pow,
    sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- `‖q(T) x‖ ≤ max_j |q(λⱼ)| ‖x‖`. -/
theorem norm_polyApply_le (q : ℝ[X]) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j, |q.eval (hT.eigenvalues hn j)| ≤ ρ) (x : E) : ‖polyApply q T x‖ ≤ ρ * ‖x‖ :=
  RichardsonIteration.norm_le_of_coord hn hT hρ fun j => by
    rw [coord_polyApply, norm_mul, norm_ofReal]
    exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)

/-- **Chebyshev acceleration.**  If the spectrum lies in `[m, M]` with `0 < m < M`, some
polynomial `q` of degree `≤ k` with `q(0) = 1` has `‖q(T) x‖ ≤ 2 ((√M - √m)/(√M + √m))^k ‖x‖`. -/
theorem chebyshev_acceleration {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hspec : ∀ j, m ≤ hT.eigenvalues hn j ∧ hT.eigenvalues hn j ≤ M) (k : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧ q.eval 0 = 1 ∧ ∀ x : E,
      ‖polyApply q T x‖ ≤ 2 * ((√M - √m) / (√M + √m)) ^ k * ‖x‖ := by
  obtain ⟨q, hdeg, h0, hq⟩ := exists_poly hm hmM k
  have hsM : √m < √M := sqrt_lt_sqrt hm.le hmM
  have hsm : 0 ≤ √m := sqrt_nonneg _
  refine ⟨q, hdeg, h0, fun x => norm_polyApply_le hn hT q ?_ (fun j =>
    hq _ (hspec j).1 (hspec j).2) x⟩
  have : 0 ≤ (√M - √m) / (√M + √m) := div_nonneg (by linarith) (by linarith)
  positivity

end Operator

end ChebyshevAcceleration
