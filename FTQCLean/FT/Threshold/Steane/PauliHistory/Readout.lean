/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Program

/-!
# Logical Z readout on the final encoded pair

The two physical Z strings have definite parities on each logical basis coset.
On a coherent qubit pair the parity histogram is exactly its joint Born law,
including when the pair is entangled with an arbitrary finite reference.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.PauliHistory

abbrev Bits := F2 × F2

def parity (x : Word) : F2 := (1 : Word) ⬝ᵥ x

def decodeZ (x : Registers) : Bits := (parity fun i => x (false,i), parity fun i => x (true,i))

noncomputable def bitKet (b : F2) : Ket := scale • css.cosetState (fun _ => b)

theorem bitKet_shift (b : F2) : bitKet b = act (Pauli.ofX (fun _ => b)) zeroKet := by
  simp only [bitKet, act, zeroKet, Gadget.steaneZeroState, mulVec_smul,
    css.toMatrix_ofX_mulVec_cosetState, zero_add]

theorem bitKet_mass (b : F2) : vecNormSq (bitKet b) = 1 := by
  rw [bitKet_shift, act, vecNormSq_mulVec_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _),
      zeroKet_mass]

theorem bitKet_support {x : Word} {b : F2} (h : bitKet b x ≠ 0) : parity x = b := by
  classical
  have mem : x - (fun _ => b) ∈ css.C_X := by
    by_contra outside
    exact h (by simp [bitKet, CSSCode.cosetState, outside])
  have eq := LinearCode.mem_dual.mp (show x - (fun _ => b) ∈ S from mem) 1 ones_mem_hamming
  rw [dotProduct_sub, sub_eq_zero] at eq
  have constParity : ∀ c : F2, (1 : Word) ⬝ᵥ (fun _ => c) = c := by decide
  exact eq.trans (constParity b)

noncomputable def basisPair (b : Bits) := tensorBlock (bitKet b.1) (bitKet b.2)

theorem basisPair_mass (b : Bits) : vecNormSq (basisPair b) = 1 := by
  rw [pair_mass]
  change (∑ x : Word, ∑ y : Word, Complex.normSq (bitKet b.1 x * bitKet b.2 y)) = 1
  simp_rw [Complex.normSq_mul, ← mul_sum]
  simp only [show ∑ y, Complex.normSq (bitKet b.2 y) = 1 from bitKet_mass _, mul_one]
  exact bitKet_mass _

private theorem basisPair_support {x : Registers} {b : Bits}
    (h : basisPair b x ≠ 0) : decodeZ x = b := by
  change _ * _ ≠ 0 at h
  exact Prod.ext (bitKet_support (left_ne_zero_of_mul h)) (bitKet_support (right_ne_zero_of_mul h))

/-- An arbitrary coherent combination in the computational logical basis. -/
noncomputable def pairKet (z : Bits → ℂ) : State := ∑ b, z b • basisPair b

/-- Parity-decoding the ideal final Z measurement has the two-qubit Born distribution. -/
theorem readout_born {Ref : Type*} [Fintype Ref] (z : Ref → Bits → ℂ) (b : Bits) :
    readout decodeZ (fun t => pairKet (z t)) b = ∑ t, Complex.normSq (z t b) := by
  apply sum_congr rfl
  intro t _
  have eval (x : Registers) : pairKet (z t) x = z t (decodeZ x) * basisPair (decodeZ x) x := by
    simp only [pairKet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_eq_single (decodeZ x)
    · intro c _ hc
      rw [show basisPair c x = 0 from by_contra fun nz => hc (basisPair_support nz).symm, mul_zero]
    · simp
  have term (x : Registers) :
      (if decodeZ x = b then Complex.normSq (pairKet (z t) x) else 0) =
        Complex.normSq (z t b) * Complex.normSq (basisPair b x) := by
    by_cases eq : decodeZ x = b
    · simp [eval, eq, Complex.normSq_mul]
    · rw [ite_eq_right eq,
        show basisPair b x = 0 from by_contra fun nz => eq (basisPair_support nz)]
      simp
  simp only [term, ← mul_sum, show ∑ x, Complex.normSq (basisPair b x) = 1 from basisPair_mass b,
    mul_one]

theorem bitKet_encoded (b : F2) : bitKet b ∈ code.codeSpace := by
  apply code.codeSpace.smul_mem
  apply css.cosetState_mem_codeSpace
  change (fun _ : Wire => b) ∈ S.dual
  rw [LinearCode.dual_dual]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · exact Hamming743.code.zero_mem
  · exact ones_mem_hamming

/-- Encoding a normalized pair of logical qubits, jointly with a finite reference,
supplies all input data required by the one-level circuit theorem. -/
noncomputable def encodedInput {Ref : Type*} [Fintype Ref] (z : Ref → Bits → ℂ)
    (hz : ∑ t, ∑ b, Complex.normSq (z t b) = 1) : Input Ref where
  ket t := pairKet (z t)
  encoded t := Encoded.sum_mem fun b _ => Encoded.smul_mem _ (tensor_encoded
    (bitKet_encoded b.1) (bitKet_encoded b.2))
  normalized := by
    rw [← readout_total decodeZ, sum_congr rfl fun b _ => readout_born z b, sum_comm]
    exact hz

end Steane713.Syndrome.PauliHistory
