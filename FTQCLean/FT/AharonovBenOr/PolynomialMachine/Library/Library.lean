/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Symbols
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Toffoli

/-!
# The complete timed library for the polynomial alphabet

The constants are maxima of actual constructed circuits. All
symbols, including idle, preparation, discard, Fourier and the
three-site gate, now have numbered implementations over the same
alphabet. There is no table of missing recipes in this result.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

def commonBodyTime := max (max 1 f.factoryTime)
  (max f.physicalToffoli.time (univ.sup fun a => (f.physicalFourier a).time))

theorem field_fits : 1 ≤ f.commonBodyTime :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem factory_fits : f.factoryTime ≤ f.commonBodyTime :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem product_fits : f.physicalToffoli.time ≤ f.commonBodyTime :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem rotation_fits (a : κˣ) : (f.physicalFourier a).time ≤ f.commonBodyTime :=
  (Finset.le_sup (f := fun c => (f.physicalFourier c).time) (mem_univ a)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

def machineTime := f.guardTime f.commonBodyTime

theorem machineTime_pos : 1 ≤ f.machineTime := f.guardTime_pos _

def machinePart : (g : (polynomialAlphabet p).Symbol) →
    TimedPart G₁ Pc (alphabetSpace G₁ g) f.machineTime
  | .inl ⟨_, g⟩ => f.fieldTimed hp hk hb g f.field_fits
  | .inr .blank => f.loadedPart hp hk f.factory_fits
  | .inr .discard => f.releasePart hp hk hb f.field_fits
  | .inr (.fourier a) => f.rotationPart hp hk hb a (f.rotation_fits a)
  | .inr .toffoli => f.productPart hp hk hb f.product_fits

def physicalLibrary : ScriptBook G₁ Γi f.machineTime :=
  TimedPart.collect (f.machinePart hp hk hb)

local notation "D" => physicalLibrary f hp hk hb

theorem library_schedule : (D).book.Schedule f.machineTime (D).capacity :=
  (D).schedule polynomial_used

theorem library_procedures : Procedures (D).book Pc :=
  TimedPart.procedures (f.machinePart hp hk hb)

theorem library_rule : (D).book.LocalRule f.nativeBoundary 1 :=
  (f.library_procedures hp hk hb).local_rule (f.library_schedule hp hk hb)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
