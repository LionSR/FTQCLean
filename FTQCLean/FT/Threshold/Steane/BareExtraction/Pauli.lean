/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Basis

/-! # Signed single-qubit labels for Steane normalizers

In the computational coset basis the two logical exponents are the parities
of the physical exponents. The central phase survives as well. -/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.Bare

abbrev Label := Pauli Unit

private theorem parity_const (b : F2) : parity (fun _ => b) = b := by revert b; decide

private theorem const_mem (b : F2) : (fun _ : Wire => b) ∈ Hamming743.code := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · exact Hamming743.code.zero_mem
  · exact ones_mem_hamming

/-- The Pauli on the decoded qubit, with the repository's signed XZ convention. -/
def project (N : Normal) : Label where
  x _ := parity N.val.x
  z _ := parity N.val.z
  phase := N.val.phase

@[simp] theorem project_one : project 1 = 1 := by
  ext <;> simp [project, parity]

/-- A transversal representative realizes every signed label in this logical basis. -/
def lift (P : Label) : Normal :=
  ⟨⟨fun _ => P.x (), fun _ => P.z (), P.phase⟩, CSSCode.mem_normalizer_toStabCode.mpr
    (by simpa only [css, CSSCode.ofWeaklySelfDual_C_Z, CSSCode.ofWeaklySelfDual_C_X,
      LinearCode.dual_dual] using And.intro (const_mem (P.x ())) (const_mem (P.z ())))⟩

@[simp] theorem project_lift (P : Label) : project (lift P) = P := by
  ext <;> simp [project, lift, parity_const]

private theorem parity_coset (x : Word) (hx : x ∈ Hamming743.code) :
    x - (fun _ => parity x) ∈ S := by
  rw [← before_mem]
  revert hx
  simp only [Hamming743.code, LinearCode.mem_ofCheck]
  revert x
  decide +kernel

/-- Entries of the ordinary one-qubit Pauli matrix, indexed by its single bit. -/
noncomputable def matrix (P : Label) : Matrix F2 F2 ℂ :=
  (Pauli.toMatrix P).submatrix (fun b _ => b) (fun b _ => b)

private theorem bit_action (N : Normal) (b : F2) :
    act N.val (bitKet b) =
      (Complex.I ^ N.val.phase.val * (-1) ^ (parity N.val.z * b).val) •
        bitKet (b + parity N.val.x) := by
  obtain ⟨hx,hz⟩ := CSSCode.mem_normalizer_toStabCode.mp N.property
  have hc : N.val.x ∈ Hamming743.code := by
    simpa only [css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual] using hx
  have dot : N.val.z ⬝ᵥ (fun _ => b) = parity N.val.z * b := by
    rw [parity, dotProduct_comm (1 : Word), dotProduct, dotProduct, sum_mul]
    simp
  have coset : css.cosetState ((fun _ => b) + N.val.x) =
      css.cosetState (fun _ => b + parity N.val.x) := by
    apply CSSCode.cosetState_eq_of_sub_mem
    have eq : (fun _ : Wire => b) + N.val.x - (fun _ => b + parity N.val.x) =
        N.val.x - (fun _ => parity N.val.x) := by
      funext i
      change b + N.val.x i - (b + _) = N.val.x i - _
      abel
    rw [eq]
    exact parity_coset _ hc
  unfold act bitKet
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofX_mul_ofZ N.val]
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul,
    css.toMatrix_ofZ_mulVec_cosetState hz]
  simp only [mulVec_smul, css.toMatrix_ofX_mulVec_cosetState]
  rw [coset, dot, Pauli.toMatrix_scalar,
    Matrix.smul_mulVec, one_mulVec]
  simp only [smul_smul]
  congr 1
  ring

/-- An exact column equation, including the complex coefficient of a Y or scalar fault. -/
theorem normal_column (N : Normal) (b : F2) :
    act N.val (bitKet b) = ∑ c, matrix (project N) c b • bitKet c := by
  rw [bit_action, sum_eq_single (b + parity N.val.x)]
  · simp [matrix, project, Pauli.toMatrix_apply, dotProduct, Pi.add_def]
  · intro c _ h
    have ne : (fun _ : Unit => c) ≠ (fun _ => b) + (project N).x :=
      fun eq => h (congrFun eq ())
    simp [matrix, Pauli.toMatrix_apply, ne]
  · simp

end Steane713.Syndrome.Bare
