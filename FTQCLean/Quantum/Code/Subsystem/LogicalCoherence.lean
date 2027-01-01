/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.GaugeBall
import FTQCLean.Quantum.Code.Subsystem.SubsystemRecovery
import FTQCLean.Quantum.Code.Enumerators.WeightEnumerator

/-!
# Off-diagonal matrix units of a logical system

Two properties of an encoded off-diagonal matrix unit M will be used.
Its coefficients vanish at every Pauli of weight below the distance.
If a local unitary error carries the data into a second encoding with
corresponding matrix unit N, the trace pairing of M with the conjugated
N is exactly the input gauge dimension.
-/

open Matrix Pauli
open scoped Kronecker

namespace Reliability

open Harper ExactMemory.LocalFaults

variable {ι A G H : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] {d t : ℕ}
  {W : Matrix (Word ι) (A × G) ℂ} {V : Matrix (Word ι) (A × H) ℂ}

omit [Fintype G] in
/-- The factorization on every error of weight at most t implies
the full distance condition for errors of weight at most 2t. -/
theorem ExactMemory.LocalFaults.Carries.distance (h : Carries W V t)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) :
    SubsystemDistance W (2 * t + 1) := by
  refine ⟨hw, fun P hP ↦ ?_⟩
  have he : P.toMatrix ∈ siteErrors (fun _ : ι ↦ F2) (t + t) :=
    Pauli.toMatrix_mem_siteErrors (by omega)
  refine rectangular_span W W ?_ (siteErrors_add_le_span_mul t t he)
  rintro _ ⟨E, hE, F, hF, rfl⟩
  obtain ⟨B, hB⟩ := h E hE
  obtain ⟨C, hC⟩ := h F hF
  refine ⟨Bᴴ * C, ?_⟩
  rw [← Matrix.mul_assoc Wᴴ Eᴴ, Matrix.mul_assoc, ← conjTranspose_mul, hB, hC,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

namespace Logical

/-- Isometric copy of the gauge for logical label a. -/
abbrev slice (W : Matrix (Word ι) (A × G) ℂ) (a : A) :=
  W.submatrix id (Prod.mk a)

/-- The encoded logical operator |a⟩⟨b|, extended by zero off the code. -/
def unit (W : Matrix (Word ι) (A × G) ℂ) (a b : A) :=
  slice W a * (slice W b)ᴴ

omit [Fintype A] [Fintype G] [DecidableEq G] in
theorem block {B : Matrix G G ℂ} {E : Matrix (Word ι) (Word ι) ℂ}
    (h : Wᴴ * E * W = (1 : Matrix A A ℂ) ⊗ₖ B) (a b : A) :
    (slice W a)ᴴ * E * slice W b = if a = b then B else 0 := by
  ext i j
  have he := congrArg (fun M ↦ M (a, i) (b, j)) h
  simp only [Matrix.mul_apply, conjTranspose_apply, slice, submatrix_apply, id_eq] at he ⊢
  split_ifs with hab <;> simpa [Matrix.one_apply, hab] using he

omit [Fintype A] in
theorem low {a b : A} (h : SubsystemDistance W d) (hab : a ≠ b)
    (u : Symp ι F2) (hu : Symp.weight u < d) :
    (sigma u * unit W a b).trace = 0 := by
  have hw : (herm u).weight < d := by rwa [GenPauli.weight_def, toSymp_herm]
  obtain ⟨B, he⟩ := h.2 (herm u) hw
  change Wᴴ * sigma u * W = _ at he
  rw [unit, ← Matrix.mul_assoc, trace_mul_cycle, block he, ite_eq_right hab.symm, trace_zero]

omit [Fintype A] in
theorem square (hw : Wᴴ * W = 1) (a b : A) :
    ((unit W a b)ᴴ * unit W a b).trace = (Fintype.card G : ℂ) := by
  have ha : (slice W a)ᴴ * slice W a = 1 := fibre_iso hw _
  have hb : (slice W b)ᴴ * slice W b = 1 := fibre_iso hw _
  rw [unit, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (slice W a)ᴴ, ha, Matrix.one_mul, trace_mul_comm, hb, trace_one]

/-- Every allowed Pauli preserves the pairing between the input
and output units, even if the output gauge is much larger. -/
theorem pairing (h : Carries W V t) (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1)
    (a b : A) (v : Symp ι F2) (hv' : Symp.weight v ≤ t) :
    (sigma v * (unit W a b)ᴴ * sigma v * unit V a b).trace = (Fintype.card G : ℂ) := by
  have hm : sigma v ∈ siteErrors (fun _ : ι ↦ F2) t :=
    Pauli.toMatrix_mem_siteErrors (by rwa [GenPauli.weight_def, toSymp_herm])
  obtain ⟨B, hB⟩ := h _ hm
  have hs : unit V a b * (sigma v * slice W b) = sigma v * slice W a := by
    have hb : (slice V b)ᴴ * slice V b = 1 := fibre_iso hv _
    rw [show sigma v * slice W b = slice V b * B from fibre_mul hB _,
      show sigma v * slice W a = slice V a * B from fibre_mul hB _,
      unit, Matrix.mul_assoc, ← Matrix.mul_assoc (slice V b)ᴴ, hb, Matrix.one_mul]
  have ha : (slice W a)ᴴ * slice W a = 1 := fibre_iso hw _
  change (sigma v * (slice W a * (slice W b)ᴴ)ᴴ * sigma v * unit V a b).trace = _
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc (unit V _ _), hs, trace_mul_cycle,
    ← Matrix.mul_assoc (sigma v), sigma_mul_self, Matrix.one_mul, trace_mul_comm, ha, trace_one]

end Logical

end Reliability
