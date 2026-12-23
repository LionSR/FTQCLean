/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Thirteen
import FTQCLean.FT.AharonovBenOr.Network.Release.RetainedThreshold

/-!
# All timed circuits over the polynomial alphabet

Both loading and tracing are ordinary source operations. The comparison
applies to mixed states from intermediate discards. It uses no assumption
on the source beyond numbering and timing for the resource bounds.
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

/-- Closure under all source vertices, including internal discards.
The auxiliary copy of the blank and the idle are used only in the proof. -/
theorem polynomial_retainable {A B : Ports} (u : Net G₁ J A B) : Retainable u := by
  apply Retainable.of_symbols _ u
  intro j g
  let idle : Net G₁ J one one := .gate (G := G₁) j (Sum.inl ⟨false, .idle⟩)
  have hi : idle.Simple := pure_symbol (p := p) (Sum.inl ⟨false, .idle⟩)
    (by intro h; cases h)
  by_cases he : g = Sum.inr Extra.discard
  · subst g
    exact Retainable.drop _ idle hi
  exact Retainable.simple (pure_symbol g he) (.gate (G := G₁) j (Sum.inr Extra.blank))
    (pure_symbol (p := p) (Sum.inr Extra.blank) (by intro h; cases h)) idle hi

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

open PhysicalClock

variable {A B : Ports} {O : Type}

local notation "D" => physicalLibrary f hp hk hb

theorem machine_output {r : ℕ} [DecidableEq O] (v : Net G₁ J LevelReduction.start B)
    (read : LevelReduction.Wire B Σp → O) (a : J → Labels (D).slots r)
    (w : LevelReduction.Hardware G₁ (sites (D).slots r J)) (ha : ∀ j, Labels.Sparse 1 (a j)) :
    (D).book.output Pc r v read a w = v.expected read :=
  Book.LocalRule.retained_output (c := Pc) (f.library_rule hp hk hb) v
    (polynomial_retainable v) read a w ha

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem machine_total :
    0 < cap (D).slots 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Numbered → v.Timed →
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (D).book.Overhead f.machineTime (D).capacity 1 ε r v ∧
      Fintype.card ((D).book.Occurrence r v) = ((D).book.compile r v).events.length ∧
      (D).book.Accurate Pc r v read (cap (D).slots 1) ε := by
  refine ⟨cap_pos _ _, ?_⟩
  intro ε hε v hn ht read
  exact Book.LocalRule.retained_threshold (c := Pc) (f.library_rule hp hk hb)
    (f.library_schedule hp hk hb) f.machineTime_pos (D).capacity_pos (D).slots_pos
    (by decide) v (polynomial_retainable v) hn ht read hε

theorem machine_total_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (D).book.Overhead f.machineTime (D).capacity 1 ε r (v x) ∧
      (D).book.Accurate Pc r (v x) read (cap (D).slots 1) ε := by
  intro r x
  have h := (f.machine_total hp hk hb).2 ε hε (v x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
