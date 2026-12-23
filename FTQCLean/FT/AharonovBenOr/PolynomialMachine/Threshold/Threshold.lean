/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Library
import FTQCLean.FT.AharonovBenOr.Network.Response.PhysicalThreshold

/-!
# A recursive stochastic threshold for the concrete polynomial library

The physical occurrence set is taken from the recursively compiled
net. Its complete correlated record is retained when choosing the
replacement channels. This version has pure source labels, charged
preparations and ideal basis reports with recursive postprocessing.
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

open PhysicalClock

variable {A B : Ports} {O : Type}

local notation "D" => physicalLibrary f hp hk hb

theorem machine_sparse {r : ℕ} (v : Net G₁ J A B)
    (a : J → Labels (D).slots r)
    (w : LevelReduction.Hardware G₁ (sites (D).slots r J))
    (ha : ∀ j, Labels.Sparse 1 (a j))
    (i : ((D).book.decoded Pc r v a w).Index) :
    ((D).book.decoded Pc r v a w).op i ∈ v.path (fun _ => false) :=
  Book.LocalRule.sparse_path (c := Pc) (f.library_rule hp hk hb) r v a w ha i

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem machine_threshold :
    0 < cap (D).slots 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Simple → v.Numbered → v.Timed →
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (D).book.Overhead f.machineTime (D).capacity 1 ε r v ∧
      Fintype.card ((D).book.Occurrence r v) = ((D).book.compile r v).events.length ∧
      (D).book.Accurate Pc r v read (cap (D).slots 1) ε := by
  refine ⟨cap_pos _ _, ?_⟩
  intro ε hε v hv hn ht read
  exact Book.LocalRule.physical_threshold (c := Pc) (f.library_rule hp hk hb)
    (f.library_schedule hp hk hb) f.machineTime_pos (D).capacity_pos (D).slots_pos
    (by decide) v hv hn ht read hε

theorem machine_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hv : ∀ x, (v x).Simple) (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (D).book.Overhead f.machineTime (D).capacity 1 ε r (v x) ∧
      (D).book.Accurate Pc r (v x) read (cap (D).slots 1) ε := by
  intro r x
  have h := (f.machine_threshold hp hk hb).2 ε hε (v x) (hv x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
