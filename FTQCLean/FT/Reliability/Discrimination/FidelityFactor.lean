/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.EnvironmentTest

/-!
# A lower bound for all factorizations of a complementary output

For any contraction test on the first environment we give a factorization
of the remaining matrix with two prescribed quadratic costs. The two
positive parts of the test are kept in separate summands.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Bath

noncomputable section

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Squared norm of a vector, with no normalization of the trace. -/
def mass (u : A → ℂ) : ℝ := (dyad u u).trace.re

omit [Fintype A] in
theorem dyad_pos (u : A → ℂ) : (dyad u u).PosSemidef := by
  let U : Matrix A Unit ℂ := Matrix.of fun i _ ↦ u i
  have he : dyad u u = U * Uᴴ := by
    ext i j
    simp [U, dyad, Matrix.mul_apply, vecMulVec_apply]
  rw [he]
  exact posSemidef_self_mul_conjTranspose _

theorem mass_nonneg (u : A → ℂ) : 0 ≤ mass u :=
  (Complex.nonneg_iff.mp (dyad_pos u).trace_nonneg).1

/-- A lower bound on squared root fidelity, in factorized form. -/
def Fidelity (K : KrausFamily A B) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ (u v : A → ℂ) {J : Type} [Fintype J] (R S : Matrix K.Index J ℂ),
    R * Sᴴ = env K (dyad u v) → a * (mass u * mass v) ≤ hs R * hs S

/-- A joint Gram matrix with two diagonal blocks and a specified cross term. -/
def Gram (P X Q₁ : Matrix A A ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (R S : Matrix A J ℂ),
    R * Rᴴ = P ∧ R * Sᴴ = X ∧ S * Sᴴ = Q₁

theorem Fidelity.gram {K : KrausFamily A B} {a : ℝ} (hk : Fidelity K a)
    {u v : A → ℂ} {P Q₁ : Matrix K.Index K.Index ℂ}
    (h : Gram P (env K (dyad u v)) Q₁) :
    a * (mass u * mass v) ≤ P.trace.re * Q₁.trace.re := by
  obtain ⟨J, i, R, S, rfl, he, rfl⟩ := h
  rw [trace_mul_comm R, trace_mul_comm S]
  exact hk.2 u v R S he

omit [Fintype A] [Fintype B] [Fintype C] in
private theorem append_adj (R : Matrix A B ℂ) (S : Matrix A C ℂ) :
    (R.fromCols S)ᴴ = Rᴴ.fromRows Sᴴ := by
  ext i
  cases i <;> rfl

omit [Fintype A] in
theorem Gram.add {P X Q₁ T Y U : Matrix A A ℂ}
    (h : Gram P X Q₁) (k : Gram T Y U) : Gram (P + T) (X + Y) (Q₁ + U) := by
  obtain ⟨J, _, R, S, rfl, rfl, rfl⟩ := h
  obtain ⟨L, _, V, W, rfl, rfl, rfl⟩ := k
  refine ⟨J ⊕ L, inferInstance, R.fromCols V, S.fromCols W, ?_, ?_, ?_⟩ <;>
    rw [append_adj, fromCols_mul_fromRows]

omit [Fintype A] in
theorem Gram.neg {P X Q₁ : Matrix A A ℂ} (h : Gram P X Q₁) :
    Gram P (-X) Q₁ := by
  obtain ⟨J, _, R, S, rfl, rfl, rfl⟩ := h
  exact ⟨J, inferInstance, R, -S, rfl, by simp, by simp⟩

omit [Fintype A] in
private theorem scale_mul (R S : Matrix A B ℂ) (b c : ℝ) :
    ((b : ℂ) • R) * ((c : ℂ) • S)ᴴ = ((b*c : ℝ) : ℂ) • (R * Sᴴ) := by
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.ofReal_mul]

omit [Fintype A] in
theorem Gram.weights {P X Q₁ : Matrix A A ℂ} (h : Gram P X Q₁) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Gram ((b : ℂ) • P) ((√(b*c) : ℂ) • X) ((c : ℂ) • Q₁) := by
  obtain ⟨J, _, R, S, rfl, rfl, rfl⟩ := h
  refine ⟨J, inferInstance, ((√b : ℝ) : ℂ) • R, ((√c : ℝ) : ℂ) • S, ?_, ?_, ?_⟩
  · rw [scale_mul, Real.mul_self_sqrt hb]
  · rw [scale_mul, Real.sqrt_mul hb]
  · rw [scale_mul, Real.mul_self_sqrt hc]

omit [Fintype B] in
theorem Gram.transform {P X Q₁ : Matrix A A ℂ} (h : Gram P X Q₁)
    (R S : Matrix B A ℂ) :
    Gram (R * P * Rᴴ) (R * X * Sᴴ) (S * Q₁ * Sᴴ) := by
  obtain ⟨J, _, U, V, rfl, rfl, rfl⟩ := h
  refine ⟨J, inferInstance, R * U, S * V, ?_, ?_, ?_⟩ <;>
    simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype A] in
theorem Gram.positive [Finite A] {P : Matrix A A ℂ} (hp : P.PosSemidef) :
    Gram P P P := by
  classical
  let _ := Fintype.ofFinite A
  have hh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have he : CFC.sqrt P * (CFC.sqrt P)ᴴ = P := by
    rw [hh.eq, CFC.sqrt_mul_sqrt_self _ hp.nonneg]
  exact ⟨A, inferInstance, CFC.sqrt P, CFC.sqrt P, he, he, he⟩

private def rearrange (R : Matrix (A × B) C ℂ) : Matrix B (A × C) ℂ :=
  Matrix.of fun i j ↦ R (j.1, i) j.2

omit [Fintype B] in
private theorem rearrange_eq (R S : Matrix (A × B) C ℂ) :
    rearrange R * (rearrange S)ᴴ = (R * Sᴴ).partialTraceLeft := by
  ext i j
  simp only [Matrix.mul_apply, partialTraceLeft_apply, Fintype.sum_prod_type, rearrange,
    of_apply, conjTranspose_apply]

omit [Fintype B] in
theorem Gram.traceLeft {P X Q₁ : Matrix (A × B) (A × B) ℂ} (h : Gram P X Q₁) :
    Gram P.partialTraceLeft X.partialTraceLeft Q₁.partialTraceLeft := by
  obtain ⟨J, _, R, S, rfl, rfl, rfl⟩ := h
  exact ⟨A × J, inferInstance, rearrange R, rearrange S, rearrange_eq _ _,
    rearrange_eq _ _, rearrange_eq _ _⟩


private theorem cross_bound (R S : Matrix A B ℂ) : hs (R * Sᴴ) ≤ hs R * hs S := by
  rw [hs, hs, hs, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, trace_mul_comm _ Sᴴ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Sᴴ * S), mul_comm]
  cases isEmpty_or_nonempty B with
  | inl he => simp [Matrix.trace]
  | inr hn =>
    exact re_mul_le (posSemidef_conjTranspose_mul_self S) (posSemidef_conjTranspose_mul_self R)

/-- An estimate on all complementary Hilbert–Schmidt norms implies the
same estimate on the costs of arbitrary factorizations. -/
theorem Separates.fidelity {K : KrausFamily A B} {a : ℝ} (h : Separates K a) :
    Fidelity K a := by
  refine ⟨h.1, ?_⟩
  intro u v J _ R S he
  have ha := h.2 (dyad u v)
  rw [← he, hs_dyad, Complex.mul_re, ← (Complex.nonneg_iff.mp
    (dyad_pos u).trace_nonneg).2, zero_mul, sub_zero] at ha
  exact ha.trans (cross_bound R S)

end

end Reliability.Bath
