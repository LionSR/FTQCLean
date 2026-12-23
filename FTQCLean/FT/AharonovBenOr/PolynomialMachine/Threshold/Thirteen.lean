/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Threshold
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Examples

/-!
# A concrete polynomial threshold without an implementation hypothesis

The rate and the recursive library are fixed before any source or
noise law is given. The source can prepare, compute and wait. The
comparison in this statement needs no discarded source ports, while
the implementation internally uses many physical discards.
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

open PhysicalClock

def retains : {A B : Ports} → Net G₁ J A B → Prop
  | _, _, .gate _ g => g ≠ Sum.inr Extra.discard
  | _, _, .thenDo u v => retains u ∧ retains v
  | _, _, .both u v => retains u ∧ retains v
  | _, _, .wires u _ _ => retains u

theorem pure_symbol (g : (polynomialAlphabet p).Symbol) (h : g ≠ Sum.inr Extra.discard) :
    SingleLine ((polynomialAlphabet p).gate g) := by
  rcases g with ⟨b, g⟩ | g
  · exact single_line g.matrix
  cases g with
  | fourier a => exact single_line (rotation a)
  | toffoli => exact single_line (forwardMatrix (productShift p))
  | blank => exact single_line (blankVector p)
  | discard => exact False.elim (h rfl)

theorem retains_simple {A B : Ports} {v : Net G₁ J A B} (h : retains v) : v.Simple := by
  induction v with
  | gate j g => exact pure_symbol g h
  | thenDo _ _ a b => exact ⟨a h.1, b h.2⟩
  | both _ _ a b => exact ⟨a h.1, b h.2⟩
  | wires _ _ _ a => exact a h

namespace Thirteen

attribute [local instance] prime

theorem radius : 0 < frame.budget := by rw [Thirteen.single]; decide

def scripts := frame.physicalLibrary positive radius Thirteen.single
def recipes := scripts.book
def comparison := frame.polynomialCoding positive radius
def rate : ℝ := cap scripts.slots 1

theorem rate_pos : 0 < rate := cap_pos _ _

theorem reduction : recipes.LocalRule frame.nativeBoundary 1 :=
  frame.library_rule positive radius Thirteen.single

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem retained_threshold (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hv : retains v) (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < rate ∧ recipes.Overhead frame.machineTime scripts.capacity 1 ε r v ∧
    Fintype.card (recipes.Occurrence r v) = (recipes.compile r v).events.length ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (recipes.Occurrence r v) Ω),
      (∀ j, law.rates j ≤ rate) →
      ∀ d : Finset (recipes.Occurrence r v) × Ω →
        LevelReduction.Hardware (polynomialAlphabet 17) (sites scripts.slots r J),
      IsProbDist (recipes.measured comparison r v read law d) ∧
        statDist (recipes.measured comparison r v read law d) (v.expected read) ≤ ε :=
  ⟨rate_pos, (frame.machine_threshold positive radius Thirteen.single).2 ε hε v
    (retains_simple hv) hn ht read⟩

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
