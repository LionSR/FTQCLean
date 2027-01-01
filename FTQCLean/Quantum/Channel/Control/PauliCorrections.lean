/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.CorrectionAverage

/-!
# Pauli correction menus

The class of a Pauli contains the two local control bits per
site. Overall signs have no effect. For any additive menu (even
with repetitions), the inverse average is a projection in the
trace pairing. The sum of all translated overlaps is fixed.
-/

open Matrix Finset Pauli
open scoped MatrixOrder ComplexOrder

namespace BellPair

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ}

/-- The control label `i` requests the tensor product Pauli
with binary symplectic vector `L i`. -/
noncomputable def pauliMenu (L : Ω → Symp ι F2) (i : Ω) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  (hermBasis ι).op (L i)

omit [Fintype Ω] in
theorem pauliMenu_unitary (L : Ω → Symp ι F2) (i : Ω) :
    pauliMenu L i ∈ unitaryGroup (ι → F2) ℂ := by
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliMenu,
    HermitianErrorBasis.conjTranspose_op, HermitianErrorBasis.op_mul_self]

omit [Fintype Ω] in
theorem pauliMenu_adjoint (L : Ω → Symp ι F2) (i : Ω) :
    (pauliMenu L i)ᴴ = pauliMenu L i :=
  (hermBasis ι).conjTranspose_op _

omit [Fintype Ω] in
/-- Sequential corrections add their labels under conjugation. -/
theorem pauliMenu_add (L : Ω → Symp ι F2) (i j : Ω)
    (X : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliMenu L i * (pauliMenu L j * X * pauliMenu L j) * pauliMenu L i =
      (hermBasis ι).op (L i + L j) * X * (hermBasis ι).op (L i + L j) := by
  let P := pauliMenu L
  have he : P i * (P j * X * P j) * P i = P i * P j * X * (P i * P j)ᴴ := by
    simp only [P, conjTranspose_mul, pauliMenu_adjoint, Matrix.mul_assoc]
  rw [he]
  obtain ⟨k, hk⟩ := exists_toMatrix_herm_mul_herm (L i) (L j)
  have hh : P i * P j = Complex.I ^ k.val • (hermBasis ι).op (L i + L j) := hk
  rw [hh, conjTranspose_smul, HermitianErrorBasis.conjTranspose_op, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, Complex.star_I_pow_mul_self, one_smul]

/-- Additivity suffices for the exact average criterion. -/
theorem pauliMenu_invariant [AddCommGroup Ω] {L : Ω → Symp ι F2}
    (hL : ∀ a b, L (a + b) = L a + L b) : Invariant (pauliMenu L) := by
  intro j X
  simp only [averageUndo_apply, pauliMenu_adjoint]
  refine congrArg (fun M : Matrix (ι → F2) (ι → F2) ℂ =>
    (Fintype.card Ω : ℝ)⁻¹ • M) ?_
  refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun i => ?_
  rw [pauliMenu_add]
  change _ = (hermBasis ι).op (L (i + j)) * X * (hermBasis ι).op (L (i + j))
  rw [hL]

/-- Overlap with a single Pauli translate. -/
noncomputable def pauliOverlap (ρ : Matrix (ι → F2) (ι → F2) ℂ) (v : Symp ι F2) : ℝ :=
  (ρ * ((hermBasis ι).op v * ρ * (hermBasis ι).op v)).trace.re

theorem pauliOverlap_zero (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    pauliOverlap ρ 0 = (ρ * ρ).trace.re := by
  simp only [pauliOverlap, hermBasis_op, herm_zero, map_one, Matrix.one_mul, Matrix.mul_one]

theorem trace_mul_pauliMenu (L : Ω → Symp ι F2) (ρ σ : Matrix (ι → F2) (ι → F2) ℂ) :
    (averageUndo (pauliMenu L) ρ * σ).trace = (ρ * averageUndo (pauliMenu L) σ).trace := by
  simp only [averageUndo_apply, Matrix.smul_mul, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.mul_sum, trace_smul, trace_sum, pauliMenu_adjoint]
  refine congrArg (fun x : ℂ => (Fintype.card Ω : ℝ)⁻¹ • x) (sum_congr rfl fun i _ => ?_)
  rw [Matrix.mul_assoc (pauliMenu L i) ρ, Matrix.mul_assoc (pauliMenu L i),
    trace_mul_comm (pauliMenu L i)]
  simp only [Matrix.mul_assoc]

/-- Purity after the average is a *linear* statistic of the
subgroup, reducing the search to one classical sum. -/
theorem trace_sq_averageUndo [AddCommGroup Ω] {L : Ω → Symp ι F2}
    (hL : ∀ a b, L (a + b) = L a + L b) (hp : ρ.PosSemidef) :
    (averageUndo (pauliMenu L) ρ * averageUndo (pauliMenu L) ρ).trace.re *
      Fintype.card Ω = ∑ i, pauliOverlap ρ (L i) := by
  have hs := (pauliMenu_invariant hL).transfer (transfer_averageUndo (pauliMenu_unitary L) hp)
  rw [trace_mul_pauliMenu, hs, averageUndo_apply, Matrix.mul_smul,
    Matrix.mul_sum, trace_smul, Complex.smul_re, smul_eq_mul, trace_sum, Complex.re_sum,
    mul_comm, mul_inv_cancel_left₀ (by positivity)]
  simp only [pauliMenu_adjoint]
  rfl

/-- The full Pauli average is depolarizing, in unnormalized form. -/
theorem sum_pauli_conj (ht : ρ.trace = 1) :
    ∑ v, (hermBasis ι).op v * ρ * (hermBasis ι).op v =
      (Fintype.card (ι → F2) : ℂ) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  simp only [HermitianErrorBasis.op_mul_mul_op_eq_sum]
  rw [sum_comm]
  simp only [← Finset.sum_smul, ← Finset.sum_mul, hermBasis_sign, sum_neg_one_pow_form]
  rw [sum_eq_single 0]
  · rw [ite_eq_left rfl, HermitianErrorBasis.coeff, (hermBasis ι).card_eq, Nat.cast_pow,
      hermBasis_op, herm_zero, map_one, Matrix.one_mul, ht, mul_one, pow_two, mul_assoc,
      mul_inv_cancel₀ (by positivity), mul_one]
  · intro v _ hv
    rw [ite_eq_right hv, zero_mul, zero_smul]
  · simp

/-- The total translated overlap is independent of the state. -/
theorem sum_pauliOverlap (ht : ρ.trace = 1) :
    ∑ v, pauliOverlap ρ v = Fintype.card (ι → F2) := by
  unfold pauliOverlap
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, sum_pauli_conj ht,
    Matrix.mul_smul, Matrix.mul_one, trace_smul, ht, smul_eq_mul, mul_one, Complex.natCast_re]

end BellPair
