/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Single
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.PackedField
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialLanes

/-!
# Protected field gates with the common clock

The clean equations come from the interpolation proof of Lemma 1.
Every gate is realized by one paid gate per coordinate after two
recovery passes, followed by paid output waits.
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

def fieldLayout (p : ℕ) [Fact p.Prime] (b : Bool) :
    Layout (fieldPorts p) (LevelReduction.Wire (width b) (fieldPorts p)) :=
  ⟨width b, Equiv.refl _⟩

variable {b : Bool}

instance : Occupied (fieldLayout p b) := by
  cases b
  · exact ⟨⟨()⟩⟩
  exact ⟨⟨none⟩⟩

def fieldStep (g : FieldGate p b) :
    LevelReduction.Program G₁ (fieldLayout p b) (fieldLayout p b) :=
  LevelReduction.Program.vertex (G := G₁) (Sum.inl ⟨b, g⟩) (Equiv.refl _) (Equiv.refl _)

theorem field_exact (g : FieldGate p b) :
    (fieldStep g).Exact (Layout.readGate (fieldLayout p b) (fieldLayout p b) g.matrix) :=
  LevelReduction.Program.vertex_exact (G := G₁) (Sum.inl ⟨b, g⟩) _ _ g.matrix rfl

def fieldLayer (g : FieldGate p b) :
    LevelReduction.Program.Batch (fun i => fieldStep (f.angles g i)) 1 :=
  LevelReduction.Program.Batch.assemble _ fun _ => rfl

theorem field_allowed (g : FieldGate p b) :
    g.matrix ∈ alphabetSpace G₁ (Sum.inl ⟨b, g⟩) :=
  Submodule.subset_span (s := Set.range (KrausFamily.single g.matrix).op) ⟨(), rfl⟩

def fieldTimed (hb : f.budget = 1) (g : FieldGate p b) {w : ℕ} (hw : 1 ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inl ⟨b, g⟩)) (f.guardTime w) :=
  protectedPart (L := fieldLayout p b) (M := fieldLayout p b) (f.fieldBank hp hk b)
    (f.single_site hp hk hb) _ (field_allowed g) (f.fieldLayer g).program
    ((f.fieldLayer g).time.le.trans hw)
    (Encodes.moves (H := fieldLayout p b) (f.lemma_one hp hk g)
      (f.fieldLayer g) (fun _ => (field_exact _).line))

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
