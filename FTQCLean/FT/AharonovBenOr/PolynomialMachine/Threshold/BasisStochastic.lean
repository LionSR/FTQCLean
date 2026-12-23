/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.BasisThreshold
import FTQCLean.FT.AharonovBenOr.Network.Basis.Canonical

/-!
# Polynomial stochastic threshold with repeated external input

The positive rate and both boundary circuits are fixed once for
the thirteen-site frame. No numbering, gate-local recovery rule
or noise-independence hypothesis is requested of the source.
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

namespace Thirteen

attribute [local instance] prime
local instance in34Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

variable {A B : Ports} [Nonempty A] [Nonempty B]

def sourceBook := frame.fullBook positive radius Thirteen.single
def sourceLoader := frame.fullLoader positive radius Thirteen.single
def sourceDecoder := frame.fullDecoder positive radius Thirteen.single

def sourceRate : ℝ := cap (frame.boundarySlots positive radius Thirteen.single) 1

theorem sourceRate_pos : 0 < sourceRate := cap_pos _ _

theorem stochastic_basis (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceRate ∧
    ∃ ho : Entrance.Bounds sourceBook sourceLoader sourceDecoder
      frame.machineTime synchronized.capacity 1 ε r z,
      Fintype.card (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z) =
        (Entrance.executed sourceBook sourceLoader sourceDecoder r z).events.length ∧
      ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
        (g : LevelReduction.Wire B (fieldPorts 17) → O),
        Entrance.Accuracy sourceBook sourceLoader sourceDecoder r z ho.timed a g sourceRate ε := by
  have h := frame.full_stochastic positive radius Thirteen.single (Entrance.canonical u)
    (Entrance.canonical_numbered _) ((Entrance.canonical_timed _).mpr ht) hε
  rw [Entrance.canonical_volume] at h
  exact ⟨sourceRate_pos, h⟩

theorem theorem12_polynomial (u : Net (polynomialAlphabet 17) J A B)
    (ht : u.Timed) {ε : ℝ} (hε : 0 < ε) :
    let z := Entrance.canonical u
    let r := depth 1 (Entrance.volume u) ε
    0 < sourceRate ∧
    ∃ ho : Entrance.Bounds sourceBook sourceLoader sourceDecoder
      frame.machineTime synchronized.capacity 1 ε r z,
      Fintype.card (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z) =
        (Entrance.executed sourceBook sourceLoader sourceDecoder r z).events.length ∧
      ∀ (a : LevelReduction.Wire A (fieldPorts 17)) (O : Type) [Fintype O] [DecidableEq O]
        (g : LevelReduction.Wire B (fieldPorts 17) → O),
        ∀ η : ℝ, 0 ≤ η → η < sourceRate →
        ∀ d : ∀ F : Finset (Entrance.Occurrence sourceBook sourceLoader sourceDecoder r z),
          Entrance.Joint sourceBook sourceLoader sourceDecoder r z ho.timed F,
        let out := independent η fun F =>
          Entrance.conditional sourceBook sourceLoader sourceDecoder r z ho.timed a g F (d F)
        IsProbDist out ∧ statDist out (Entrance.expected u a g) ≤ ε := by
  intro z r
  obtain ⟨h, ho, he, ha⟩ := stochastic_basis u ht hε
  refine ⟨h, ho, he, ?_⟩
  intro a O _ _ g η h₀ h₁ d
  have hx := Entrance.independent _ _ _ (ha a O g)
    h₀ (h₁.le.trans (cap_le_one _ _)) h₁.le d
  rw [Entrance.canonical_expected] at hx
  exact hx

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
