/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Extraction.Gates

/-!
# Fixed-record transfer with incorrect reported syndromes

The measured word is physical. Pulling a measurement row through the selected
and discarded Paulis identifies its ideal row and its complex coefficient. All
verifier words are unchanged by this reindexing, including rejected outcomes.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.WaitHistory Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.Extraction

def measuredWord (f : Labels) (a : Axis) (b : Bool) := inBasis a (candidateWord f b)

def pull (f : Labels) (a : Axis) (b : Bool) : HalfRaw ≃ HalfRaw where
  toFun r := (r.1,r.2.1,r.2.2.1 - (measuredWord f a b).x, r.2.2.2 - (spareWord f b).x)
  invFun r := (r.1,r.2.1,r.2.2.1 + (measuredWord f a b).x, r.2.2.2 + (spareWord f b).x)
  left_inv r := by simp
  right_inv r := by simp

noncomputable def scalar (f : Labels) (a : Axis) (b : Bool) (r : HalfRaw) :=
  coefficient (measuredWord f a b) r.2.2.1 * coefficient (spareWord f b) r.2.2.2

@[simp] theorem scalar_mass (f : Labels) (a : Axis) (b : Bool) (r : HalfRaw) :
    Complex.normSq (scalar f a b r) = 1 := by simp [scalar, Complex.normSq_mul]

/-- True data word at the end of this half-round. -/
def out (h : Half) (f : Labels) (a : Axis) (P : Pauli Wire) :=
  accumulate h.waits (late h.backup) (dataWord f a h.backup * h.seen P)

/-- Word whose syndrome the controller actually sees. -/
def observed (h : Half) (f : Labels) (a : Axis) (P : Pauli Wire) :=
  component a (h.seen P).x (h.seen P).z + (measuredWord f a h.backup).x

noncomputable def amp (h : Half) (f : Labels) (a : Axis) (P : Pauli Wire) (r : HalfRaw) :=
  scalar f a h.backup r * halfAmp h.detector (h.report a P) (pull f a h.backup r)

noncomputable def instrument (h : Half) (f : Labels) (a : Axis) (r : HalfRaw) : CNOT.EndBlock :=
  let b := (halfRecord r).port
  scalar f a b r • ((Pauli.toMatrix (accumulate h.waits (late b) 1)).mulVecLin.comp
    ((Pauli.toMatrix (dataWord f a b)).mulVecLin.comp ((half h.detector a (pull f a b r)).comp
      (Pauli.toMatrix (accumulate h.waits (early b) 1)).mulVecLin)))

theorem transfer (h : Half) (f : Labels) (a : Axis) (r : HalfRaw) (P : Pauli Wire)
    {d : Ket} (hd : d ∈ code.codeSpace) :
    instrument h f a r (act P d) = amp h f a P r • act (out h f a P) d := by
  by_cases nz : verifier (h.detector false) r.1 = 0
  · simp [instrument, amp, half, halfAmp, factor, pull, nz]
  · rw [instrument, port_of_primary h r nz]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    change _ • act _ (act _ (half _ _ _ (act _ (act P d)))) = _
    rw [← act_mul (accumulate h.waits (early h.backup) 1) P, accumulate_one,
      half_pauli _ _ _ _ hd]
    simp only [act, mulVec_smul, smul_smul]
    apply congrArg (amp h f a P r • ·)
    change act _ (act _ (act (h.seen P) d)) = _
    rw [← act_mul (dataWord ..), ← act_mul, accumulate_one]
    rfl

theorem mass (h : Half) (f : Labels) (a : Axis) (P : Pauli Wire) :
    ∑ r, Complex.normSq (amp h f a P r) = 1 := by
  simp only [amp, Complex.normSq_mul, scalar_mass, one_mul]
  exact ((pull f a h.backup).sum_comp (fun r => Complex.normSq
    (halfAmp h.detector (h.report a P) r))).trans (half_mass ..)

theorem reported {h : Half} {f : Labels} {a : Axis} {P : Pauli Wire} {r : HalfRaw}
    (nz : amp h f a P r ≠ 0) : report r.2.2.1 = report (observed h f a P) := by
  have on := right_ne_zero_of_mul nz
  have eq : report ((pull f a h.backup r).2.2.1) = h.report a P := by
    by_contra no
    exact on (by simp [halfAmp, no])
  change report (r.2.2.1 - (measuredWord f a h.backup).x) = _ at eq
  have sub (x y : Word) : report (x-y) = report x - report y := Matrix.mulVec_sub ..
  have add (x y : Word) : report (x+y) = report x + report y := Matrix.mulVec_add ..
  rw [sub] at eq
  rw [observed, add]
  exact sub_eq_iff_eq_add.mp eq

end Steane713.Syndrome.Extraction
