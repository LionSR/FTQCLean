/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Inverse.InverseTrace

/-!
# Resolvents on a qubit tensored with a spectator

The two off-diagonal components of a bipartite matrix are measured in
the X and Y bases. Their contributions to the inverse-trace estimate
add. The two diagonal blocks control the third component.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Inverse

noncomputable section

abbrev Q := Fin 2

abbrev Joint (B : Type) := Matrix (Q × B) (Q × B) ℂ

variable {B : Type}

def firstId (A : Matrix B B ℂ) : Joint B := (1 : Matrix Q Q ℂ) ⊗ₖ A

/-- Twice a joint state minus the identity tensored with its marginal. -/
def fluctuation (M : Joint B) : Joint B :=
  M + M - firstId M.partialTraceLeft

def transverse (M : Joint B) (z : ℂ) : Matrix B B ℂ :=
  z • M.bipartiteBlock 0 1 + star z • M.bipartiteBlock 1 0

def longitudinal (M : Joint B) : Matrix B B ℂ :=
  M.bipartiteBlock 0 0 - M.bipartiteBlock 1 1

theorem marginal (M : Joint B) :
    M.partialTraceLeft = M.bipartiteBlock 0 0 + M.bipartiteBlock 1 1 := by
  ext i j
  simp [partialTraceLeft_apply, Q, Fin.sum_univ_two]

theorem block_adjoint {M : Joint B} (h : M.IsHermitian) (i j : Q) :
    (M.bipartiteBlock i j)ᴴ = M.bipartiteBlock j i := by
  ext a b
  exact congrFun (congrFun h.eq (j, a)) (i, b)

theorem transverse_hermitian {M : Joint B} (h : M.IsHermitian) (z : ℂ) :
    (transverse M z).IsHermitian := by
  unfold transverse
  unfold IsHermitian
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_star,
    block_adjoint h, block_adjoint h, add_comm]

theorem longitudinal_hermitian {M : Joint B} (h : M.IsHermitian) :
    (longitudinal M).IsHermitian := by
  unfold longitudinal
  unfold IsHermitian
  rw [conjTranspose_sub, block_adjoint h, block_adjoint h]

theorem longitudinal_le [Fintype B] [DecidableEq B] {M : Joint B}
    (hm : M.PosSemidef) (ha : M.partialTraceLeft.PosDef) :
    energy M.partialTraceLeft (longitudinal M) ≤ M.partialTraceLeft⁻¹.trace.re := by
  apply energy_le ha (longitudinal_hermitian hm.isHermitian)
  · rw [marginal, longitudinal, add_sub, add_right_comm, add_sub_cancel_right]
    exact (hm.submatrix (fun i ↦ (0, i))).add (hm.submatrix (fun i ↦ (0, i)))
  · have he : M.partialTraceLeft - longitudinal M =
        M.bipartiteBlock 1 1 + M.bipartiteBlock 1 1 := by
      rw [marginal, longitudinal]
      abel
    rw [he]
    exact (hm.submatrix (fun i ↦ (1, i))).add (hm.submatrix (fun i ↦ (1, i)))

private theorem diag₀ (M : Joint B) :
    (fluctuation M).bipartiteBlock 0 0 = longitudinal M := by
  ext i j
  simp [fluctuation, marginal M, longitudinal, firstId]

private theorem diag₁ (M : Joint B) :
    (fluctuation M).bipartiteBlock 1 1 = -longitudinal M := by
  ext i j
  simp [fluctuation, marginal M, longitudinal, firstId]

private theorem off₀ (M : Joint B) :
    (fluctuation M).bipartiteBlock 0 1 =
      M.bipartiteBlock 0 1 + M.bipartiteBlock 0 1 := by
  ext i j
  simp [fluctuation, firstId]

private theorem off₁ (M : Joint B) :
    (fluctuation M).bipartiteBlock 1 0 =
      M.bipartiteBlock 1 0 + M.bipartiteBlock 1 0 := by
  ext i j
  simp [fluctuation, firstId]

variable [Fintype B]

private theorem by_left (A : Matrix B B ℂ) (M : Joint B) (i j : Q) :
    (firstId A * M).bipartiteBlock i j = A * M.bipartiteBlock i j := by
  ext a b
  simp [firstId, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

private theorem by_right (A : Matrix B B ℂ) (M : Joint B) (i j : Q) :
    (M * firstId A).bipartiteBlock i j = M.bipartiteBlock i j * A := by
  ext a b
  simp [firstId, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

private theorem prod (M N : Joint B) (i j : Q) :
    (M * N).bipartiteBlock i j =
      M.bipartiteBlock i 0 * N.bipartiteBlock 0 j +
      M.bipartiteBlock i 1 * N.bipartiteBlock 1 j := by
  ext a b
  simp [Q, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

variable [DecidableEq B]

theorem first_inv (A : Matrix B B ℂ) : (firstId A)⁻¹ = firstId A⁻¹ := by
  rw [firstId, firstId, inv_kronecker, inv_one]

omit [DecidableEq B] in
theorem tr_first (A : Matrix B B ℂ) : (firstId A).trace.re = 2 * A.trace.re := by
  simp [firstId, trace_kronecker, Q]

theorem zero_first (A : Matrix B B ℂ) (M : Joint B) :
    ((firstId A)⁻¹ * fluctuation M * (firstId A)⁻¹).trace.re = 0 := by
  rw [first_inv, ← trace_partialTraceLeft, marginal, by_right, by_right, by_left, by_left,
    diag₀, diag₁, mul_neg, neg_mul, add_neg_cancel, trace_zero, Complex.zero_re]

omit [DecidableEq B] in
private theorem transverse_pair (U P R : Matrix B B ℂ) :
    U * (P + P) * U * (R + R) * U + U * (R + R) * U * (P + P) * U =
      (U * (P + R) * U * (P + R) * U +
         U * (Complex.I • P + star Complex.I • R) * U *
         (Complex.I • P + star Complex.I • R) * U) +
      (U * (P + R) * U * (P + R) * U +
         U * (Complex.I • P + star Complex.I • R) * U *
         (Complex.I • P + star Complex.I • R) * U) := by
  simp only [Complex.star_def, Complex.conj_I, neg_smul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, neg_mul, mul_neg, smul_add, smul_neg, smul_smul, Complex.I_mul_I, one_smul]
  abel

theorem energy_blocks (A : Matrix B B ℂ) (M : Joint B) :
    energy (firstId A) (fluctuation M) =
      2 * (energy A (longitudinal M) + energy A (transverse M 1) +
        energy A (transverse M Complex.I)) := by
  simp only [energy, first_inv, ← trace_partialTraceLeft
    (firstId A⁻¹ * fluctuation M * firstId A⁻¹ * fluctuation M * firstId A⁻¹),
    marginal (firstId A⁻¹ * fluctuation M * firstId A⁻¹ * fluctuation M * firstId A⁻¹),
    by_left, by_right, prod (_ * firstId A⁻¹), diag₀, diag₁, off₀, off₁, add_mul,
    mul_neg, neg_mul, neg_neg]
  simp only [transverse, star_one, one_smul]
  have hw := transverse_pair A⁻¹ (M.bipartiteBlock 0 1) (M.bipartiteBlock 1 0)
  apply_fun fun T ↦ T.trace.re at hw
  simp only [trace_add, Complex.add_re] at hw ⊢
  linarith


/-- An upper bound for the inverse trace on the two outcomes
of a measurement in an equatorial basis. -/
def PairBound (M : Joint B) (h : ℝ) (z : ℂ) : Prop :=
  let A := M.partialTraceLeft
  let X := transverse M z
  (A + X).PosDef ∧ (A + X)⁻¹.trace.re ≤ h ∧ (A - X).PosDef ∧ (A - X)⁻¹.trace.re ≤ h

theorem PairBound.le {M : Joint B} {h : ℝ} {z : ℂ} (ht : PairBound M h z)
    (ha : M.partialTraceLeft.PosDef) (hm : M.IsHermitian) :
    M.partialTraceLeft⁻¹.trace.re + energy M.partialTraceLeft (transverse M z) ≤ h := by
  obtain ⟨hp, h₁, hn, h₂⟩ := ht
  linarith [lower ha (transverse_hermitian hm z) hp hn]

/-- Depolarization on the first qubit with Bloch multiplier r. -/
def depol (r : ℝ) (M : Joint B) : Joint B :=
  r • M + ((1 - r) / 2) • firstId M.partialTraceLeft

omit [Fintype B] [DecidableEq B] in
theorem double_depol (r : ℝ) (M : Joint B) :
    firstId M.partialTraceLeft + r • fluctuation M = depol r M + depol r M := by
  simp only [fluctuation, depol, smul_sub, smul_add]
  module

private theorem inv_double {A : Matrix B B ℂ} (ha : A.PosDef) :
    A⁻¹.trace.re = 2 * (A + A)⁻¹.trace.re := by
  have hb := ha.add_posSemidef ha.posSemidef
  have he : A⁻¹ = (A + A)⁻¹ + (A + A)⁻¹ := by
    calc A⁻¹ = (A + A)⁻¹ * (A + A) * A⁻¹ := by rw [left hb, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, add_mul, right ha, mul_add, mul_one]
  rw [he, trace_add, Complex.add_re, two_mul]

/-- The order-one inverse moment for a depolarizing qubit is controlled by
four equatorial compressions on the other system. -/
theorem order_one {M : Joint B} {h r : ℝ} (hm : M.PosSemidef)
    (ha : M.partialTraceLeft.PosDef) (hx : PairBound M h 1) (hy : PairBound M h Complex.I)
    (hr : 0 ≤ r) (hr' : r < 1) :
    (depol r M).PosDef ∧ (1 - r ^ 2) * (depol r M)⁻¹.trace.re ≤ 4 * h := by
  have hp : (firstId M.partialTraceLeft).PosDef := PosDef.one.kronecker ha
  have hd : (depol r M).PosDef := by
    unfold depol
    rw [add_comm]
    exact (hp.smul (by linarith : 0 < (1 - r) / 2)).add_posSemidef (hm.smul hr)
  refine ⟨hd, ?_⟩
  have ht : (fluctuation M).IsHermitian :=
    (hm.isHermitian.add hm.isHermitian).sub hp.isHermitian
  have hk : (firstId M.partialTraceLeft + fluctuation M).PosSemidef := by
    rw [fluctuation, add_sub_cancel]
    exact hm.add hm
  have he := upper hp ht hk (zero_first M.partialTraceLeft M) hr hr'
  rw [inv_double hd]
  rw [double_depol, first_inv, tr_first, energy_blocks] at he
  have h₁ := hx.le ha hm.isHermitian
  have h₂ := hy.le ha hm.isHermitian
  have h₃ := longitudinal_le hm ha
  have hs : M.partialTraceLeft⁻¹.trace.re ≤ h :=
    le_trans (le_add_of_nonneg_right
      (energy_nonneg ha (transverse_hermitian hm.isHermitian 1))) h₁
  have hk' : 0 ≤ 1 + r - 2 * r ^ 2 := by nlinarith
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 + r)
  linarith [mul_nonneg hk' (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (sq_nonneg r)]


end

end Reliability.Inverse
