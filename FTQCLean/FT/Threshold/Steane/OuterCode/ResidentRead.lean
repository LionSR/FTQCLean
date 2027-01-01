/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.ResidentBudget

/-! # Inspecting the computational-basis output of the resident consumer

The twice-decoded Z bit is constant on the support of a framed encoded zero.
This diagnostic concerns the outgoing ket before any additional noisy read
gates. Its support statement retains all syndrome and factory records. -/

open Finset Matrix Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Resident

theorem display_zero (E : Frames) (u : Words) (nz : applyFrames E zero u ≠ 0) :
    BareRead.Nested.display u = BareRead.reported (decoded fun j => (E j).x) := by
  let shift : Words := fun j => (E j).x
  have keep : zero (u-shift) ≠ 0 := right_ne_zero_of_mul nz
  have valid : Valid (u-shift) := by
    classical
    by_contra out
    exact keep (by simp [zero_entry,out])
  have word : decoded u = parities (u-shift) + decoded shift := by
    simpa only [sub_add_cancel] using decoded_shift valid shift
  have innerCode : parities (u-shift) ∈ Hamming743.code := by
    simpa only [LinearCode.dual_dual] using isWeaklySelfDual_dual valid.2
  have even : ∀ x : Word, accepts x = true → parity x = 0 := by decide +kernel
  change BareRead.reported (decoded u) = _
  rw [word,BareRead.report_shift innerCode,even _ ((accepts_iff _).mpr valid.2),zero_add]

theorem zero_target : target .bit = zero := by
  unfold target basisKet BareRead.basis
  rw [one_mulVec,mulVec_single_one]
  rfl

theorem output_bit {n} (h : History n) (g : Gates h .bit) (r : Record h) (d : Old × Old → ℂ)
    (u : Words) (nz : consume h .bit g r d u ≠ 0) :
    BareRead.Nested.display u =
      BareRead.reported (decoded fun j => (outgoing h.ec (incoming h .bit) j).x) := by
  rw [transfer,zero_target,Pi.smul_apply,smul_eq_mul] at nz
  exact display_zero _ _ (right_ne_zero_of_mul nz)

end Steane713.Ancilla.Preparation.Outer.Resident
