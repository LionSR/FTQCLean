/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.BareExtraction.Readout

/-! # The 49 destructive measurements of a twice-encoded qubit

The input is the concatenated CSS isometry. The physical matrix consists of
seven disjoint copies of the actual seven-wire QICLean instrument. Rows
retain all 49 bits and act on a possibly entangled reference. -/

open Matrix Finset QuantumCircuit Steane713.Ancilla
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction

/-- A basis word of the `49` qubits of the two-level block: one word of seven bits per wire. -/
abbrev Steane713.Ancilla.Preparation.Nested.Words := Wire → Word

namespace Steane713.Syndrome.BareRead.Nested

open Steane713.Ancilla.Preparation.Nested (Words)

abbrev Seed := Wire → Bank

noncomputable def encoder : Matrix Word F2 ℂ := Matrix.of fun x b => bitKet b x

theorem encoder_apply (z : F2 → ℂ) : encoder *ᵥ z = encode z := by
  funext x
  simp only [encoder, Matrix.mulVec, dotProduct, of_apply, encode, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm ..

/-- Assemble the native Kraus bras in raw-record order. Squared norms are
summed over the rows, so distinct records never interfere. -/
noncomputable def rows (a : Axis) (v : Bank) : Matrix Word Word ℂ :=
  Matrix.of fun m x => (circuit a v).kraus KrausGate.ev ((records a v).symm m) (fun _ => ()) x

private theorem inner_row (a : Axis) (v : Bank) (m : Word) (b : F2) :
    let P := measured a v 1
    (rows a v * encoder) m b = rawAmp P m * basis a (parity (m - P.x)) b := by
  let z : Unit → F2 → ℂ := fun _ => Pi.single b 1
  have h := congrFun (branch_eq a v ((records a v).symm m) 1 z) ()
  have clean : encode (Pi.single b 1) = bitKet b := by simp [encode, Pi.single_apply, ite_smul]
  rw [Matrix.mul_apply]
  change (((circuit a v).kraus KrausGate.ev ((records a v).symm m)) *ᵥ bitKet b) (fun _ => ()) = _
  simpa only [branch, z, clean, act, map_one, one_mulVec, Equiv.apply_symm_apply, Pi.smul_apply,
    smul_eq_mul, slice, mulVec_single_one, Matrix.col_apply] using h

/-- Two uses of the same encoding, first on the logical qubit and then on
each of its seven wires. Preparation of this input is external to the read. -/
noncomputable def encodeTwice : Matrix Words F2 ℂ := (piKron fun _ : Wire => encoder) * encoder

private theorem encoder_isometry : encoderᴴ * encoder = 1 := by
  ext a b
  change (∑ x, star (bitKet a x) * bitKet b x) = _
  by_cases eq : a = b
  · subst b
    rw [Matrix.one_apply_eq]
    simp only [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      ← Complex.ofReal_sum, show ∑ x, Complex.normSq (bitKet a x) = 1 from bitKet_mass a,
      Complex.ofReal_one]
  · rw [Matrix.one_apply_ne eq]
    apply sum_eq_zero
    intro x _
    by_cases ha : bitKet a x = 0
    · simp [ha]
    · have hb : bitKet b x = 0 := by
        by_contra nz
        exact eq ((bitKet_support ha).symm.trans (bitKet_support nz))
      simp [hb]

theorem twice_isometry : encodeTwiceᴴ * encodeTwice = 1 := by
  let innerEnc := piKron fun _ : Wire => encoder
  have unit : innerEncᴴ * innerEnc = 1 := by
    change (piKron _)ᴴ * piKron _ = _
    rw [piKron_conjTranspose, piKron_mul]
    simp only [encoder_isometry, piKron_one]
  change (innerEnc * encoder)ᴴ * (innerEnc * encoder) = _
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc innerEncᴴ, unit, Matrix.one_mul,
    encoder_isometry]

noncomputable def readTwice (a : Axis) (v : Seed) : Matrix Words Words ℂ :=
  piKron fun j => rows a (v j)

/-- The leaf matrix acts directly on the twice-encoded input. -/
noncomputable def branch {R : Type*} (a : Axis) (v : Seed) (m : Words)
    (z : R → F2 → ℂ) : R → ℂ :=
  fun t => (readTwice a v *ᵥ (encodeTwice *ᵥ z t)) m

def inner (a : Axis) (v : Seed) (j : Wire) : Pauli Wire := measured a (v j) 1

def word (a : Axis) (v : Seed) (m : Words) : Word :=
  fun j => parity (m j - (inner a v j).x)

noncomputable def factor (a : Axis) (v : Seed) (m : Words) : ℂ :=
  ∏ j, rawAmp (inner a v j) (m j)

def flips (a : Axis) (v : Seed) : Word := fun j => reported (inner a v j).x

def display (m : Words) : F2 := reported fun j => reported (m j)

private theorem basis_product (a : Axis) (k : Ket) :
    (piKron fun _ : Wire => basis a) *ᵥ k = basisMap a k := by
  cases a
  · simp [basis, basisMap]
  · rfl

private theorem outer_row (a : Axis) (v : Seed) (m : Words) (k : Ket) :
    (readTwice a v *ᵥ ((piKron fun _ : Wire => encoder) *ᵥ k)) m =
      factor a v m * basisMap a k (word a v m) := by
  rw [mulVec_mulVec, readTwice, piKron_mul, ← basis_product]
  change (∑ x : Word, (∏ j, (rows a (v j) * encoder) (m j) (x j)) * k x) =
    _ * ∑ x : Word, (∏ j, basis a (word a v m j) (x j)) * k x
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [inner_row, prod_mul_distrib, factor, word, inner, mul_assoc]

theorem branch_eq {R : Type*} (a : Axis) (v : Seed) (m : Words) (z : R → F2 → ℂ) :
    let u := word a v m
    branch a v m z = (factor a v m * bitKet (parity u) u) • slice a z (parity u) := by
  funext t
  simp only [branch, encodeTwice, ← mulVec_mulVec, outer_row, encoder_apply, rotated, entry,
    Pi.smul_apply, slice, smul_eq_mul, mul_assoc]

theorem display_eq (a : Axis) (v : Seed) (m : Words)
    (live : factor a v m * bitKet (parity (word a v m)) (word a v m) ≠ 0) :
    display m = parity (word a v m) + reported (flips a v) := by
  have nonzero := left_ne_zero_of_mul live
  have innerReports : (fun j => reported (m j)) = word a v m + flips a v := by
    funext j
    let P := inner a v j
    have nz : rawAmp P (m j) ≠ 0 := (prod_ne_zero_iff.mp nonzero) j (mem_univ j)
    have mem := bit_mem (right_ne_zero_of_mul nz)
    change reported (m j) = parity (m j - P.x) + reported P.x
    simpa only [sub_add_cancel] using report_shift mem P.x
  rw [display, innerReports, report_shift (bit_mem (right_ne_zero_of_mul live))]

end Steane713.Syndrome.BareRead.Nested
