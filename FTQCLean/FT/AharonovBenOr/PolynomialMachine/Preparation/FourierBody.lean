/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Verified
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Fourier

/-!
# A concrete intercolumn circuit for each logical weighted Fourier gate

The input code and output code both have degree d. The intermediate
code has degree 2d and is discarded through a connected, private
feed-forward network. The low-degree auxiliary is fault-verified by
the physical program itself. This is a replacement recipe.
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

variable [Nonempty I]

def physicalLower : LevelReduction.Program G₁ Letters Letters :=
  f.lower (verified Low)

def physicalFourier (c : κˣ) : LevelReduction.Program G₁ Letters Letters :=
  f.connectedFourier (verified Low) c

theorem physical_lower_moves (hk : 0 < f.budget) :
    Moves f.physicalLower 1 f.highEncoding f.encodeWord :=
  f.lower_moves (by omega) (verified_source _)

theorem physical_fourier_moves (hk : 0 < f.budget) (c : κˣ) :
    Moves (f.physicalFourier c) 1 f.encodeWord (f.encodeWord * weightedFourier p c) :=
  f.connected_fourier_moves (by omega) (verified_source _) c

theorem physical_fourier_clean (hk : 0 < f.budget) (c : κˣ) {A}
    (ha : (f.physicalFourier c).act 0 A) :
    ∃ z : ℂ, A * f.encodeWord = z • (f.encodeWord * weightedFourier p c) :=
  Moves.line (f.physical_fourier_moves hk c) ha

theorem physical_fourier_fault (hk : 0 < f.budget) (c : κˣ) {A}
    (ha : (f.physicalFourier c).act 1 A) :
    ∃ s : Finset I, s.card ≤ 1 ∧
      A * f.encodeWord ∈ Window s (f.encodeWord * weightedFourier p c) := by
  obtain ⟨s, hs, hm⟩ := f.physical_fourier_moves hk c le_rfl ha
  refine ⟨s, hs, ?_⟩
  simpa only [union_empty] using hm _ (t := ∅) (by simp) (window_unit _ _)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
