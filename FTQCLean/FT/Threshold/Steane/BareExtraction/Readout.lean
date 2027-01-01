/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.BareExtraction.ReadCircuit
import FTQCLean.FT.Threshold.Steane.BareExtraction.Program
import FTQCLean.FT.Threshold.Steane.WaitHistory.Readout

/-! # A logical measurement with a live reference and adaptive continuation

Every physical read path, including a zero-amplitude one, contracts the live
reference by a scalar times the bare measurement bra. Hamming correction
turns an arbitrary fixed Pauli into one seed-dependent classical bit flip.
The raw multiplicity disappears exactly when the continuation uses the
corrected bit. -/

open Finset Matrix QuantumCircuit Steane713.Ancilla
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction
open Steane713.Syndrome.WaitHistory

namespace Steane713.Syndrome.BareRead

noncomputable def encode (z : F2 → ℂ) : Ket := ∑ b, z b • bitKet b

noncomputable def slice {R : Type*} (a : Axis) (z : R → F2 → ℂ) (b : F2) : R → ℂ :=
  fun t => (basis a *ᵥ z t) b

theorem rotated (a : Axis) (z : F2 → ℂ) :
    basisMap a (encode z) = encode (basis a *ᵥ z) := by
  cases a
  · simp [basisMap, basis]
  · change H.mulVecLin (encode z) = encode (Qubit.hadamard *ᵥ z)
    simp only [encode, map_sum, map_smul, mulVecLin_apply, Bare.hadamard_column, smul_sum,
      smul_smul, mulVec, dotProduct, sum_smul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]

theorem entry (z : F2 → ℂ) (u : Word) :
    encode z u = bitKet (parity u) u * z (parity u) := by
  simp only [encode, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single (parity u), mul_comm]
  · intro b _ ne
    simp [show bitKet b u = 0 from by_contra fun nz => ne (bitKet_support nz).symm]
  · simp

def reported (m : Word) : F2 := parity (correctWord m)

def measured (a : Axis) (v : Bank) (E : Pauli Wire) := inBasis a (whole v * E)

/-- The exact amplitude of the extra raw information emitted by this block. -/
noncomputable def rawAmp (P : Pauli Wire) (m : Word) : ℂ :=
  coefficient P m * bitKet (parity (m - P.x)) (m - P.x)

noncomputable def branch {R : Type*} (a : Axis) (v : Bank) (p : (circuit a v).Index)
    (E : Pauli Wire) (z : R → F2 → ℂ) : R → ℂ :=
  fun t => (((circuit a v).kraus KrausGate.ev p) *ᵥ act E (encode (z t))) (fun _ => ())

theorem branch_eq {R : Type*} (a : Axis) (v : Bank) (p : (circuit a v).Index)
    (E : Pauli Wire) (z : R → F2 → ℂ) :
    let m := records a v p
    let P := measured a v E
    branch a v p E z = rawAmp P m • slice a z (parity (m - P.x)) := by
  funext t
  simp only [branch, kraus_row, rotated, entry, rawAmp, measured, slice, Pi.smul_apply,
    smul_eq_mul, mul_assoc]

theorem bit_mem {b : F2} {u : Word} (nz : bitKet b u ≠ 0) : u ∈ Hamming743.code := by
  have mem : u - (fun _ => b) ∈ S := by
    by_contra no
    exact nz (by simp [bitKet, CSSCode.cosetState, show css.C_X = S from rfl, no])
  have inc : u - (fun _ => b) ∈ Hamming743.code := by
    simpa only [LinearCode.dual_dual] using isWeaklySelfDual_dual mem
  have c : (fun _ : Wire => b) ∈ Hamming743.code := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · exact Hamming743.code.zero_mem
    · exact ones_mem_hamming
  simpa using Hamming743.code.add_mem inc c

theorem report_shift {u : Word} (hu : u ∈ Hamming743.code) (f : Word) :
    reported (u + f) = parity u + reported f := by
  have hr : report u = 0 := LinearCode.mem_ofCheck.mp hu
  have hadd : report (u + f) = report u + report f := mulVec_add ..
  simp [reported, correctWord, hadd, hr, add_sub_assoc, parity, dotProduct_add]

theorem flip_of_one (a : Axis) (v : Bank) (E : Pauli Wire)
    (budget : (whole v).weight + E.weight ≤ 1) : reported (measured a v E).x = 0 := by
  have wt : (measured a v E).weight = (whole v * E).weight := by
    cases a
    · rfl
    · simp only [GenPauli.weight_eq_card_support]
      apply congrArg Finset.card
      ext i
      simp [measured, inBasis, GenPauli.mem_support, Pauli.transversalHFun, or_comm]
  have small := readable_small (measured a v E)
    (wt.le.trans ((GenPauli.weight_mul_le _ _).trans budget))
  unfold Readable at small
  simp [reported, correctWord, small, parity]

/-- The continuation may inspect the reported bit and act on the full live
reference. Summing native Kraus paths gives the bare measurement with the
seed's actual report flip. No normalization or accepted-record premise occurs. -/
theorem adaptive_read {R : Type*} (a : Axis) (v : Bank) (E : Pauli Wire)
    (z : R → F2 → ℂ) (K : F2 → (R → ℂ) →ₗ[ℂ] ℂ) :
    let P := measured a v E
    (∑ m : Word, Complex.normSq
      (K (reported m) (branch a v ((records a v).symm m) E z))) =
      ∑ b, Complex.normSq (K (b + reported P.x) (slice a z b)) := by
  let P := measured a v E
  let f (b : F2) := Complex.normSq (K (b + reported P.x) (slice a z b))
  change _ = ∑ b, f b
  rw [← Equiv.sum_comp (Equiv.addRight P.x) (fun m => Complex.normSq
    (K (reported m) (branch a v ((records a v).symm m) E z)))]
  have term (u : Word) : Complex.normSq
      (K (reported (u + P.x)) (branch a v ((records a v).symm (u + P.x)) E z)) =
        ∑ b, Complex.normSq (bitKet b u) * f b := by
    rw [sum_eq_single (parity u)]
    · simp only [branch_eq, Equiv.apply_symm_apply, ← show P = measured a v E from rfl,
        add_sub_cancel_right, rawAmp, map_smul, smul_eq_mul, Complex.normSq_mul, coefficient_mass,
        one_mul]
      by_cases h : bitKet (parity u) u = 0
      · simp [h]
      · rw [report_shift (bit_mem h)]
    · intro b _ ne
      simp [show bitKet b u = 0 from by_contra fun nz => ne (bitKet_support nz).symm]
    · simp
  simp only [Equiv.coe_addRight, term]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul, show ∑ u, Complex.normSq (bitKet b u) = 1 from bitKet_mass b, one_mul]

end Steane713.Syndrome.BareRead
