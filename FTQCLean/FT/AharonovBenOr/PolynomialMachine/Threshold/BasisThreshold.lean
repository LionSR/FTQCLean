/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Interfaces
import FTQCLean.FT.AharonovBenOr.Network.Basis.Threshold
import FTQCLean.FT.AharonovBenOr.Network.Basis.Volume

/-!
# A polynomial-code threshold from external input to physical output

The machine is fixed before the supplied word, chosen report,
fault-record law and joint operations. In particular its input
count and running time are bounded in terms of the corresponding
source quantities and its volume.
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

theorem polynomial_small (p : ℕ) [Fact p.Prime] : Entrance.Small (polynomialAlphabet p) := by
  intro g
  rcases g with ⟨_ | _, _⟩ | g
  · change max (Fintype.card Unit) (Fintype.card Unit) ≤ 3
    decide
  · change max (Fintype.card (Option Unit)) (Fintype.card (Option Unit)) ≤ 3
    decide
  change max (Fintype.card (Extra.input g)) (Fintype.card (Extra.output g)) ≤ 3
  have h₀ : Fintype.card LevelReduction.start ≤ 3 := by decide
  have h₁ : Fintype.card LevelReduction.one ≤ 3 := by decide
  have h₃ : Fintype.card three ≤ 3 := by decide
  cases g
  · exact max_le h₁ h₁
  · exact max_le h₃ h₃
  · exact max_le h₀ h₁
  · exact max_le h₁ h₀

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk


local instance in31Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)


local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb

local notation "n₁" => boundarySlots f hp hk hb
local notation "P₃" => fullBook f hp hk hb
local notation "L₃" => fullLoader f hp hk hb
local notation "R₃" => fullDecoder f hp hk hb

variable {A B : Ports} [Nonempty A] [Nonempty B]
    [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem full_bounds (u : Net G₁ J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    Entrance.Bounds P₃ L₃ R₃ f.machineTime (D₁).capacity 1 ε (depth 1 (Entrance.volume u) ε) u :=
  Entrance.bounds P₃ L₃ R₃ f.machineTime_pos (D₁).capacity_pos (f.boundary_pos hp hk hb)
    (by decide) hε (polynomial_small p)
    (Entrance.cost P₃ L₃ R₃ (f.full_schedule hp hk hb) f.machineTime_pos (D₁).capacity_pos
      (f.boundary_pos hp hk hb) (by decide) ε u hn ht)

theorem full_stochastic (u : Net G₁ J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Entrance.volume u) ε
    ∃ ho : Entrance.Bounds P₃ L₃ R₃ f.machineTime (D₁).capacity 1 ε r u,
      Fintype.card (Entrance.Occurrence P₃ L₃ R₃ r u) =
        (Entrance.executed P₃ L₃ R₃ r u).events.length ∧
      ∀ (a : LevelReduction.Wire A Σp) (O : Type) [Fintype O] [DecidableEq O]
        (g : LevelReduction.Wire B Σp → O),
        Entrance.Accuracy P₃ L₃ R₃ r u ho.timed a g (cap n₁ 1) ε := by
  intro r
  have ho := f.full_bounds hp hk hb u hn ht hε
  refine ⟨ho, Entrance.count P₃ L₃ R₃ ho.once, ?_⟩
  intro a O _ _ g
  obtain ⟨_, _, ha⟩ := Entrance.threshold P₃ L₃ R₃
    (c := Pc) (f.full_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.full_writes hp hk hb) (f.full_correct hp hk hb) (f.full_aligned hp hk hb)
    (f.full_schedule hp hk hb) f.machineTime_pos (D₁).capacity_pos (f.boundary_pos hp hk hb)
    (by decide) u (polynomial_complete _) hn ht a g hε
  exact ha

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
