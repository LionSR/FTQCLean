/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.BasisThreshold
import FTQCLean.FT.AharonovBenOr.Network.Basis.Coherent

/-!
# Control of local diamond error on the same physical architecture

The smaller signed threshold is separate from the positive law.
All rates and all supplied words use the same fixed schedule.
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

open SignedClock

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk


local instance in32Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)


local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb

local notation "n₁" => boundarySlots f hp hk hb
local notation "P₃" => fullBook f hp hk hb
local notation "L₃" => fullLoader f hp hk hb
local notation "R₃" => fullDecoder f hp hk hb

variable {A B : Ports} [Nonempty A] [Nonempty B]
    [Fintype J] [DecidableEq J]

theorem full_coherent (u : Net G₁ J A B) (hn : u.Numbered) (ht : u.Timed)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Entrance.volume u) ε
    Entrance.Bounds P₃ L₃ R₃ f.machineTime (D₁).capacity 1 (min (ε / 2) (1 / 2)) r u ∧
    (Entrance.physical P₃ L₃ R₃ r u).Numbered ∧ (Entrance.physical P₃ L₃ R₃ r u).Timed ∧
    ∀ (a : LevelReduction.Wire A Σp) (O : Type) [Fintype O] [DecidableEq O]
      (g : LevelReduction.Wire B Σp → O),
      Entrance.Coherent P₃ L₃ R₃ r u a g (limit n₁) ε := by
  intro r
  have hδ : 0 < min (ε / 2) (1 / 2) := by positivity
  have ho := f.full_bounds hp hk hb u hn ht hδ
  refine ⟨ho, Entrance.physical_numbered P₃ L₃ R₃ ho.once,
    (Entrance.physical_resources P₃ L₃ R₃ r u).2.2.2.mpr ho.timed, ?_⟩
  intro a O _ _ g
  obtain ⟨_, _, _, ha⟩ := Entrance.coherent_threshold P₃ L₃ R₃
    (c := Pc) (f.full_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.full_writes hp hk hb) (f.full_correct hp hk hb) (f.full_aligned hp hk hb)
    (f.full_schedule hp hk hb) f.machineTime_pos (D₁).capacity_pos (f.boundary_pos hp hk hb)
    (by decide) u (polynomial_complete _) hn ht a g hε
  exact ha

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
