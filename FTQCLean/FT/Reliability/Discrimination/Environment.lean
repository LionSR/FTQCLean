/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.QubitGram
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# The one-qubit environment separates all input matrices

We bound the least squared singular value of the complementary map
in terms of the displacement of the tracial state. In particular the
complementary map of every nonunital qubit channel is injective. For the
qualitative statement see Park and Lee, proof of Theorem 9 (arXiv:1510.05816).
-/

open Matrix
open scoped ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

/-- A rank-one matrix in bra-ket notation. -/
def dyad (u v : A → ℂ) : Matrix A A ℂ := vecMulVec u (star v)

/-- The complementary map in the basis of Kraus indices. -/
def env (K : KrausFamily A B) : Matrix A A ℂ →ₗ[ℂ] Matrix K.Index K.Index ℂ where
  toFun X := Matrix.of fun i j ↦ (K.op i * X * (K.op j)ᴴ).trace
  map_add' X Y := by ext; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by ext; simp [Matrix.mul_smul, Matrix.smul_mul]

/-- The Stinespring vector on a pure input, arranged in a rectangle. -/
def imageVec (K : KrausFamily A B) (u : A → ℂ) : Matrix B K.Index ℂ :=
  Matrix.of fun b i ↦ (K.op i *ᵥ u) b

omit [Fintype B] in
theorem map_dyad (K : KrausFamily A B) (u v : A → ℂ) :
    K.map (dyad u v) = imageVec K u * (imageVec K v)ᴴ := by
  ext i j
  simp only [KrausFamily.map_apply, dyad, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
    Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, imageVec,
    of_apply, Pi.star_apply]

theorem env_dyad (K : KrausFamily A B) (u v : A → ℂ) :
    env K (dyad u v) = ((imageVec K v)ᴴ * imageVec K u)ᵀ := by
  ext i j
  change (K.op i * vecMulVec u (star v) * (K.op j)ᴴ).trace = _
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, dotProduct_comm]
  rfl

theorem env_adjoint (K : KrausFamily A B) (X : Matrix A A ℂ) :
    env K Xᴴ = (env K X)ᴴ := by
  ext i j
  change (K.op i * Xᴴ * (K.op j)ᴴ).trace = star (K.op j * X * (K.op i)ᴴ).trace
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Squared norm of a complementary off-diagonal entry as a physical
output overlap. No orthogonality or normalization is needed. -/
theorem env_overlap (K : KrausFamily A B) (u v : A → ℂ) :
    hs (env K (dyad u v)) = (K.map (dyad u u) * K.map (dyad v v)).trace.re := by
  rw [env_dyad, hs_transpose, hs, conjTranspose_mul, conjTranspose_conjTranspose,
    map_dyad, map_dyad, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm _ (imageVec K u)]
  simp only [Matrix.mul_assoc]

theorem hs_dyad (u v : A → ℂ) :
    hs (dyad u v) = ((dyad u u).trace * (dyad v v).trace).re := by
  have hh : (dyad u v)ᴴ = dyad v u := by
    ext i j
    simp only [dyad, conjTranspose_apply, vecMulVec_apply, star_mul, Pi.star_apply, star_star]
  rw [hs, hh, dyad, dyad, dyad, dyad, vecMulVec_mul_vecMulVec, trace_vecMulVec,
    trace_vecMulVec, trace_vecMulVec, dotProduct_smul, dotProduct_comm (star u), smul_eq_mul]

private theorem hs_I (X : Matrix A A ℂ) : hs (Complex.I • X) = hs X := by
  rw [hs, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul, hs]

private theorem hs_split (X : Matrix A A ℂ) :
    hs (X + Xᴴ) + hs (Complex.I • (X - Xᴴ)) = 4 * hs X := by
  rw [hs_I]
  simp only [hs, conjTranspose_add, conjTranspose_sub, conjTranspose_conjTranspose,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub,
    trace_mul_comm X Xᴴ, Complex.add_re, Complex.sub_re]
  ring

private theorem spectral_qubit {X : Matrix Q Q ℂ} (hx : X.IsHermitian) :
    ∃ (u v : Q → ℂ) (x y : ℝ), (dyad u u).trace = 1 ∧ (dyad v v).trace = 1 ∧
      (dyad v u).trace = 0 ∧ dyad u u + dyad v v = 1 ∧
      X = (x : ℂ) • dyad u u + (y : ℂ) • dyad v v ∧ hs X = x ^ 2 + y ^ 2 := by
  let U : Matrix Q Q ℂ := hx.eigenvectorUnitary.val
  let w (i : Q) : Q → ℂ := fun j ↦ U j i
  have hl : Uᴴ * U = 1 := hx.eigenvectorUnitary.property.1
  have hr : U * Uᴴ = 1 := hx.eigenvectorUnitary.property.2
  have he (i j : Q) : (dyad (w j) (w i)).trace = if i = j then 1 else 0 := by
    rw [dyad, trace_vecMulVec, dotProduct_comm]
    change (Uᴴ * U) i j = _
    rw [hl, Matrix.one_apply]
  have hd (z : Q → ℂ) : U * diagonal z * Uᴴ =
      z 0 • dyad (w 0) (w 0) + z 1 • dyad (w 1) (w 1) := by
    have hz : diagonal z = single 0 0 (z 0) + single 1 1 (z 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hz, Matrix.mul_add, Matrix.add_mul, mul_single_mul_conjTranspose_eq_smul_vecMulVec,
      mul_single_mul_conjTranspose_eq_smul_vecMulVec]
    rfl
  refine ⟨w 0, w 1, hx.eigenvalues 0, hx.eigenvalues 1, by simp [he], by simp [he],
    by simp [he], ?_, ?_, ?_⟩
  · have h := hd (fun _ ↦ 1)
    rw [diagonal_one, mul_one, hr, one_smul, one_smul] at h
    exact h.symm
  · exact hx.spectral_theorem.trans (hd _)
  · rw [hs, hx.eq, ← sq, hx.trace_pow_eq_sum_eigenvalues_pow]
    simp [Q, Fin.sum_univ_two, ← Complex.ofReal_pow]

private theorem hermitian_lower {K : KrausFamily Q Q} (hk : K.IsTP)
    {X : Matrix Q Q ℂ} (hx : X.IsHermitian) :
    loss (K.map 1) * hs X ≤ hs (env K X) := by
  obtain ⟨u, v, x, y, hu, hv, ho, hi, hX, hsX⟩ := spectral_qubit hx
  have h (a b : Q → ℂ) :
      (imageVec K a * (imageVec K b)ᴴ).trace = (dyad a b).trace := by
    rw [← map_dyad, KrausFamily.trace_map hk]
  have ht : ((imageVec K u)ᴴ * imageVec K v).trace = 0 := by
    rw [trace_mul_comm, h, ho]
  have hh := gram_bound ((h u u).trans hu) ((h v v).trans hv) ht x y
  rw [hsX, hX, map_add, map_smul, map_smul, env_dyad, env_dyad, ← transpose_smul,
    ← transpose_smul, ← transpose_add, hs_transpose, ← hi, map_add, map_dyad, map_dyad]
  exact hh

/-- The squared least singular value of the complementary map is at least
one minus the square root of one minus the squared displacement. -/
theorem environment_lower {K : KrausFamily Q Q} (hk : K.IsTP) (X : Matrix Q Q ℂ) :
    loss (K.map 1) * hs X ≤ hs (env K X) := by
  have ha : (X + Xᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hb : (Complex.I • (X - Xᴴ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_sub,
      conjTranspose_conjTranspose, neg_smul, ← smul_neg, neg_sub]
  have h := add_le_add (hermitian_lower hk ha) (hermitian_lower hk hb)
  rw [← mul_add, hs_split, map_add, map_smul, map_sub, env_adjoint, hs_split] at h
  linarith

theorem loss_positive {K : KrausFamily Q Q} (hk : K.IsTP) (hu : K.map 1 ≠ 1) :
    0 < loss (K.map 1) := by
  refine loss_pos ((KrausFamily.isKrausCPTP_map hk).map_posSemidef PosSemidef.one).isHermitian
    ?_ hu
  rw [KrausFamily.trace_map hk]
  norm_num [Q]

end

end Reliability.Bath
