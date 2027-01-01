/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterToric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Coherent rotations

* `rotation θ`: the rotation `exp (- i θ Z) = cos θ - i sin θ Z` of one qubit.
* `distToId_rotation_le`: its distance to the identity is at most `4 |θ|`.
* `toric_rotation_threshold`: **coherent `Z` rotations of the toric code with angles below
  `exp (-145) / 256` are corrected by minimum-weight decoding**, with an error that tends to zero.
  This is not new: Theorem 18 of Z. Han et al., arXiv:2609.20537, has a bound exponential in `L`;
  see also Theorem 1 of S. Tamiya and M. Koashi, arXiv:2609.20708.
-/

open Finset Matrix LocationChannels ClusterChannels ClusterToric Toric

namespace ClusterRotation

/-- The rotation `exp (- i θ Z)`. -/
noncomputable def rotation (θ : ℝ) : Matrix F2 F2 ℂ :=
  (Real.cos θ : ℂ) • 1 - (Complex.I * Real.sin θ) • xzMat 0 1

/-- The rotation is the diagonal matrix with entries `exp (- i θ)` and `exp (i θ)`. -/
theorem rotation_eq_diagonal (θ : ℝ) : rotation θ =
    Matrix.diagonal fun s => if s = 0 then Complex.exp (-(θ * Complex.I)) else
      Complex.exp (θ * Complex.I) := by
  have h10 : ¬ (1 : F2) = 0 := by decide
  have h01 : ¬ (0 : F2) = 1 := by decide
  have v1 : (1 : F2).val = 1 := rfl
  have v0 : (0 : F2).val = 0 := rfl
  have e1 : Complex.exp (θ * Complex.I) = Real.cos θ + Real.sin θ * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have e2 : Complex.exp (-(θ * Complex.I)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  rw [e1, e2]
  ext t s
  rcases F2.eq_zero_or_eq_one t with rfl | rfl <;> rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    simp [rotation, xzMat, h10, h01, v0, v1] <;> ring

theorem isKrausFamily_rotation (θ : ℝ) : IsKrausFamily fun _ : Unit => rotation θ := by
  have h : ∀ z : ℂ, star (Complex.exp z) * Complex.exp z = Complex.exp (star z + z) := fun z => by
    rw [Complex.exp_add]
    exact congrArg (· * _) (Complex.exp_conj z).symm
  unfold IsKrausFamily
  rw [univ_unique, sum_singleton, rotation_eq_diagonal, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext s
  dsimp only [Pi.star_apply]
  split_ifs <;> rw [h] <;> simp

/-- The coefficients of the rotation. -/
theorem coef_rotation (θ : ℝ) (q : F2 × F2) : coef (rotation θ) q =
    if q = (0, 0) then (Real.cos θ : ℂ) else
      if q = (0, 1) then -(Complex.I * Real.sin θ) else 0 := by
  have h10 : ¬ (1 : F2) = 0 := by decide
  have h01 : ¬ (0 : F2) = 1 := by decide
  have h11 : (1 : F2) + 1 = 0 := by decide
  have v1 : (1 : F2).val = 1 := rfl
  have v0 : (0 : F2).val = 0 := rfl
  obtain ⟨a, b⟩ := q
  simp only [coef, rotation, Matrix.trace, Matrix.diag, Matrix.mul_apply, F2.sum_eq,
    conjTranspose_apply, xzMat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  all_goals simp [h10, h01, h11, v0, v1]
  ring

/-- **A rotation by a small angle is close to the identity.** -/
theorem distToId_rotation_le (θ : ℝ) : distToId (fun _ : Unit => rotation θ) ≤ 4 * |θ| := by
  have h10 : ¬ (1 : F2) = 0 := by decide
  have h01 : ¬ (0 : F2) = 1 := by decide
  have hs := Real.abs_sin_le_one θ
  have hc := Real.abs_cos_le_one θ
  have hsθ : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
  have h0 : ‖(Real.cos θ : ℂ) * star (Real.cos θ : ℂ) - 1‖ = |Real.sin θ| * |Real.sin θ| := by
    have e : (Real.cos θ : ℂ) * star (Real.cos θ : ℂ) - 1 =
        ((-(Real.sin θ * Real.sin θ) : ℝ) : ℂ) := by
      have e1 : star (Real.cos θ : ℂ) = Real.cos θ := Complex.conj_ofReal _
      rw [e1, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      linarith [Real.sin_sq_add_cos_sq θ, sq (Real.sin θ), sq (Real.cos θ)]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul]
  have key : distToId (fun _ : Unit => rotation θ) =
      ‖(Real.cos θ : ℂ) * star (Real.cos θ : ℂ) - 1‖ + 2 * (|Real.cos θ| * |Real.sin θ|) +
        |Real.sin θ| * |Real.sin θ| := by
    unfold distToId gram idGram
    simp only [univ_unique, sum_singleton, coef_rotation, Fintype.sum_prod_type, F2.sum_eq,
      Prod.mk.injEq, Prod.mk_eq_zero, h10, h01, and_true, and_false,
      ite_true, ite_false, star_zero, mul_zero, zero_mul, sub_zero, norm_zero, add_zero, norm_mul,
      norm_neg, norm_star, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [key, h0]
  have h1 := mul_le_mul_of_nonneg_right hs (abs_nonneg (Real.sin θ))
  have h2 := mul_le_mul_of_nonneg_right hc (abs_nonneg (Real.sin θ))
  linarith

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **Coherent `Z` rotations of all qubits of the toric code** with angles, which may depend on the
qubit, at most `θ < exp (-145) / 256`: after ideal syndrome measurement and a correction of minimum
weight the state tends to the encoded state for `L → ∞`, also if it is entangled with a reference
system. -/
theorem toric_rotation_threshold {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < Real.exp (-145) / 256) {ε : ℝ}
    (hε : 0 < ε) : ∃ L₀, ∀ L ≥ L₀, ∀ (hL : 2 ≤ L) (C : (Site L ⊕ Site L → F2) → Symp (Edge L) F2),
      IsMinWeight (checks hL) C → ∀ α : Edge L → ℝ, (∀ e, |α e| ≤ θ) →
      ∀ ψ : (Edge L → F2) × A → ℂ, star ψ ⬝ᵥ ψ = 1 →
      (∀ a, (fun x => ψ (x, a)) ∈ (toricCode L hL).toStabCode.codeSpace) →
      traceDistance (vecMulVec ψ (star ψ))
        (corrected (checks hL) C (fun e (_ : Unit) => rotation (α e)) ψ) ≤ ε := by
  obtain ⟨L₀, h⟩ := toric_threshold (J := Unit) (A := A) (p := 4 * θ) (by linarith)
    (by rw [toricThreshold_eq]; linarith) hε
  exact ⟨L₀, fun L hLL hL C hC α hα ψ hψ1 hψ => h L hLL hL C hC _
    (fun e => isKrausFamily_rotation _)
    (fun e => (distToId_rotation_le _).trans (by linarith [hα e])) ψ hψ1 hψ⟩

end ClusterRotation
