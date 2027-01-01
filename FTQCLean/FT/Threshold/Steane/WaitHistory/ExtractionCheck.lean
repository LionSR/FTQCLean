/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Extraction.Resident

/-!
# Scheduled half-rounds with optional extraction faults

The compact wait-only case executes the original physical operator. A labelled
case also executes the physical candidate and pair locations on the same clock
schedule. Both feed the same raw record and true data frame to the controller.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.Extraction

namespace Steane713.Syndrome.WaitHistory

structure Check extends Half where
  extraction : Option Extraction.Labels

def Check.ofHalf (h : Half) : Check := ⟨h,none⟩
instance : Coe Half Check := ⟨Check.ofHalf⟩

def Check.labels (c : Check) : Extraction.Labels := c.extraction.getD 0

@[simp] theorem Check.labels_ofHalf (h : Half) : (Check.ofHalf h).labels = 0 := rfl

def Check.word (c : Check) (a : Axis) (P : Pauli Wire) : Word := match c.extraction with
  | none => component a (c.seen P).x (c.seen P).z
  | some f => observed c.toHalf f a P

def Check.exiting (c : Check) (a : Axis) (P : Pauli Wire) : Pauli Wire := match c.extraction with
  | none => c.toHalf.out P
  | some f => Extraction.out c.toHalf f a P

noncomputable def Check.weight (c : Check) (a : Axis) (P : Pauli Wire) (r : HalfRaw) : ℂ :=
  match c.extraction with
  | none => c.toHalf.amp a P r
  | some f => Extraction.amp c.toHalf f a P r

noncomputable def Check.run (c : Check) (a : Axis) (r : HalfRaw) : CNOT.EndBlock :=
  match c.extraction with
  | none => c.toHalf.branch a r
  | some f => residentMap c.toHalf f a r

theorem Check.transfer (c : Check) (a : Axis) (r : HalfRaw) (P : Pauli Wire) {d : Ket}
    (hd : d ∈ code.codeSpace) :
    c.run a r (act P d) = c.weight a P r • act (c.exiting a P) d := by
  cases c with
  | mk h f => cases f with
    | none => exact half_transfer h a r P hd
    | some f =>
      dsimp only [Check.run, Check.weight, Check.exiting]
      rw [residentMap, LinearMap.coe_copy]
      exact (resident_eq h f a r (act P d)).trans (Extraction.transfer h f a r P hd)

theorem Check.mass (c : Check) (a : Axis) (P : Pauli Wire) :
    ∑ r, Complex.normSq (c.weight a P r) = 1 := by
  cases c with
  | mk h f => cases f with
    | none => exact half_mass h.detector (h.report a P)
    | some f => exact Extraction.mass h f a P

theorem Check.reported {c : Check} {a : Axis} {P : Pauli Wire} {r : HalfRaw}
    (nz : c.weight a P r ≠ 0) : report r.2.2.1 = report (c.word a P) := by
  cases c with
  | mk h f =>
    cases f with
    | some f => exact Extraction.reported nz
    | none =>
      change h.amp a P r ≠ 0 at nz
      change _ = h.report a P
      by_contra no
      exact nz (by simp [Half.amp, halfAmp, no])

end Steane713.Syndrome.WaitHistory
