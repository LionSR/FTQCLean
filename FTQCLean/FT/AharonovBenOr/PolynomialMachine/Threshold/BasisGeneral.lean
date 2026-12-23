/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.BasisStochastic
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.BasisCoherent

/-!
# Polynomial threshold for local general noise

The stabilized norm measures each post-gate device relative to
identity. The local replacement variant also covers rectangular
devices. Both conclusions use the same explicitly charged circuit.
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

namespace Thirteen

attribute [local instance] prime
local instance in35Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

variable {A B : Ports} [Nonempty A] [Nonempty B]

attribute [local irreducible] SignedClock.limit

def sourceLimit : ℝ := limit (frame.boundarySlots positive radius Thirteen.single)
theorem sourceLimit_pos : 0 < sourceLimit := limit_pos _

theorem coherent_basis (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceLimit ∧
    Entrance.Bounds sourceBook sourceLoader sourceDecoder frame.machineTime
      synchronized.capacity 1 (min (ε / 2) (1 / 2)) r z ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Numbered ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Timed ∧
    ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
      (g : LevelReduction.Wire B (fieldPorts 17) → O),
      Entrance.Coherent sourceBook sourceLoader sourceDecoder r z a g sourceLimit ε := by
  have h := frame.full_coherent positive radius Thirteen.single (Entrance.canonical u)
    (Entrance.canonical_numbered _) ((Entrance.canonical_timed _).mpr ht) hε
  rw [Entrance.canonical_volume] at h
  exact ⟨sourceLimit_pos, h⟩

theorem theorem13_polynomial (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceLimit ∧
    Entrance.Bounds sourceBook sourceLoader sourceDecoder frame.machineTime
      synchronized.capacity 1 (min (ε / 2) (1 / 2)) r z ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Numbered ∧
    (Entrance.physical sourceBook sourceLoader sourceDecoder r z).Timed ∧
    ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
      (g : LevelReduction.Wire B (fieldPorts 17) → O),
      ∀ η : ℝ, 0 ≤ η → η < sourceLimit →
      ∀ d : PostGate (polynomialAlphabet 17)
        (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z),
        d.Within η →
        let out := Entrance.measured sourceBook sourceLoader sourceDecoder r z a g d.after
        IsProbDist out ∧ statDist out (Entrance.expected u a g) ≤ ε := by
  intro z r
  obtain ⟨h, ho, hn, ht', ha⟩ := coherent_basis u ht hε
  refine ⟨h, ho, hn, ht', ?_⟩
  intro a O _ _ g η h₀ h₁ d hd
  have hx := ha a O g η h₀ h₁ d.after (hd.close h₀)
  rw [Entrance.canonical_expected] at hx
  exact hx

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
