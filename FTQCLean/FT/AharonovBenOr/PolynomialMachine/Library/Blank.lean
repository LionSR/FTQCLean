/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.FourierStage
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Lift

/-!
# Verified initialization at an empty physical boundary

This prepares the computational zero label, including its coherent
sum over all degree-d zero-constant polynomials. A single marked
operation is allowed anywhere in the factory or the output waits.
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

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {m : ℕ}

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

local notation "ZeroC" => zeroLabelCode f.points f.nz f.degree

def blankVector (p : ℕ) [Fact p.Prime] : Act (fieldPorts p) one LevelReduction.start :=
  loadWord (fun _ => (0 : ZMod p))

theorem zero_allowed (q : ℕ) [Fact q.Prime] :
    blankVector q ∈ alphabetSpace (polynomialAlphabet q) (Sum.inr Extra.blank) := by
  change blankVector q ∈ Submodule.span ℂ (Set.range (KrausFamily.single (blankVector q)).op)
  exact Submodule.subset_span ⟨(), rfl⟩

theorem zero_read : Layout.readGate (cell p) (vacuum p) (blankVector p) =
    freshState (0 : κ) := by
  ext x i
  change (if (fun _ : one => x) = (fun _ => (0 : κ)) then (1 : ℂ) else 0) =
    if x = 0 then 1 else 0
  have he : (fun _ : one => x) = (fun _ => (0 : κ)) ↔ x = 0 :=
    ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
  simp only [he]

omit [Nonempty I] [DecidableEq I] in
theorem zero_encoded : f.encodeWord * freshState (0 : κ) = uniformColumn ZeroC := by
  ext x i
  rw [Matrix.mul_apply]
  simp only [freshState, Matrix.of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte]
  change syndromeTarget (ZeroC).toAddSubgroup (x - 0) = syndromeTarget _ x
  rw [sub_zero]

def blankBody : LevelReduction.Program G₁ ((vacuum p).many I) Letters :=
  liftSource (verified ZeroC)

theorem blank_carries {P : LevelReduction.Program G₁ ∅ₚ Letters}
    (h : Source P (uniformColumn ZeroC) 1)
    {u : Stage G₁ m Γi LevelReduction.start one} (he : u.forget = (liftSource P).net) :
    Carries (f.polynomialCoding hp hk) u (alphabetSpace G₁ (Sum.inr Extra.blank)) := by
  refine Moves.carries (L := vacuum p) (M := cell p) (f.polynomial_site_code hp hk)
    hk (zero_allowed p) (P := liftSource P) ?_ he
  change Moves _ _ _ ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) *
    Layout.readGate (cell p) (vacuum p) (blankVector p))
  rw [cell_encoded, zero_read, zero_encoded]
  exact h.moves _

def blankStage : Stage G₁ f.blankBody.size Γi LevelReduction.start one :=
  Script.place f.blankBody.net le_rfl

theorem blank_stage : f.blankStage.events.Nodup ∧ f.blankStage.Timed ∧
    f.blankStage.ticks = f.blankBody.time ∧ f.blankStage.space = f.blankBody.space ∧
    Procedure (f.polynomialCoding hp hk) (alphabetSpace G₁ (Sum.inr Extra.blank)) f.blankStage := by
  let P := f.blankBody
  have hd := Script.place_once P.net le_rfl
  have hi := f.blank_carries hp hk (verified_source ZeroC) (Script.place_forget P.net le_rfl)
  exact ⟨hd, (Script.place_timed P.net le_rfl).mpr P.timed, Script.place_ticks _ _,
    Script.place_space _ _, .of_fresh hd ⟨fun x => Empty.elim x⟩ (hi.spread hd)⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
