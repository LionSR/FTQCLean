/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Readout

/-!
# The Steane logical gates in the computational basis

The transversal matrices used on the encoded pair implement the usual
Hadamard and controlled bit addition, including their phases and normalization.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.PauliHistory

private theorem amplitude_scale : halfRoot * scale = (1 / 4 : ℂ) := by
  have two : halfRoot ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  calc halfRoot * scale = (halfRoot ^ 2) ^ 2 := by change halfRoot * halfRoot ^ 3 = _; ring
    _ = _ := by rw [two]; norm_num

private theorem cosets (x : Word) :
    (x ∈ Hamming743.code ↔ x ∈ S ∨ x - 1 ∈ S) ∧ ¬ (x ∈ S ∧ x - 1 ∈ S) := by
  simp only [← before_mem, Hamming743.code, LinearCode.mem_ofCheck]
  revert x
  decide +kernel

theorem plus_basis : plusKet = halfRoot • (bitKet 0 + bitKet 1) := by
  classical
  funext x
  rw [plusKet_apply]
  have shift : (fun _ : Wire => (1 : F2)) = (1 : Word) := rfl
  have zero : (fun _ : Wire => (0 : F2)) = (0 : Word) := rfl
  have h := cosets x
  change (if x ∈ Hamming743.code then (1 / 4 : ℂ) else 0) =
    halfRoot * (scale * css.cosetState (fun _ => 0) x + scale * css.cosetState (fun _ => 1) x)
  simp only [CSSCode.cosetState, shift, zero, sub_zero, show css.C_X = S from rfl]
  by_cases h₀ : x ∈ S <;> by_cases h₁ : x - 1 ∈ S <;> simp_all [amplitude_scale]

private theorem z_basis (b : F2) : act (Pauli.ofZ (1 : Word)) (bitKet b) =
    ((-1 : ℂ) ^ b.val) • bitKet b := by
  have hz : (1 : Word) ∈ css.C_X.dual := by simpa [css, LinearCode.dual_dual] using ones_mem_hamming
  have parityRep : ∀ c : F2, (1 : Word) ⬝ᵥ (fun _ => c) = c := by decide
  rw [act, bitKet, mulVec_smul, CSSCode.toMatrix_ofZ_mulVec_cosetState hz, parityRep, smul_comm]

theorem h_zero : H *ᵥ bitKet 0 = halfRoot • (bitKet 0 + bitKet 1) :=
  H_zero.trans plus_basis

theorem h_one : H *ᵥ bitKet 1 = halfRoot • (bitKet 0 - bitKet 1) := by
  conv_lhs => rw [bitKet_shift 1]
  change H *ᵥ (Pauli.toMatrix (Pauli.ofX (1 : Word)) *ᵥ zeroKet) = _
  rw [mulVec_mulVec, Clifford.transversalH_mul_toMatrix, PauliAut.transversalH_ofX,
    ← mulVec_mulVec, H_zero, plus_basis, mulVec_smul, mulVec_add]
  change halfRoot • (act (Pauli.ofZ (1 : Word)) (bitKet 0) + act (Pauli.ofZ (1 : Word))
    (bitKet 1)) = _
  rw [z_basis, z_basis]
  norm_num [sub_eq_add_neg, show (1 : F2).val = 1 from rfl]

private theorem basis_coset (b : Bits) :
    basisPair b = (scale * scale) • css.twoBlock.cosetState
      (pack (fun _ => b.1) (fun _ => b.2)) := by
  rw [coset_product]
  funext x
  simp only [basisPair, tensorBlock, bitKet, Pi.smul_apply, smul_eq_mul, pack,
    Bool.false_eq_true, ite_false, ite_true]
  ring

theorem cnot_basis (a b : F2) : U *ᵥ basisPair (a,b) = basisPair (a,b+a) := by
  rw [basis_coset, mulVec_smul, logical_basis, basis_coset]
  rfl

end Steane713.Syndrome.PauliHistory
