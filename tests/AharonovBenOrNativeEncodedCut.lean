/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.ObservationCut

/-! Regression checks for addressed encoded cuts and spectator coherences. -/

open scoped Matrix
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.CleanPhaseRange
open FTQCLean.AharonovBenOr.NativeEncodedCut

/-- Even the identity matrix fails the independent row-translation test.
Simultaneously translating both indices would not detect this. -/
example : ¬ ShiftFixed (⊤ : AddSubgroup (ZMod 2))
    (1 : Matrix (ZMod 2 × Unit) (ZMod 2 × Unit) ℂ) := by
  intro h
  have hw := h.left 1 (by simp) ((0 : ZMod 2), ()) ((0 : ZMod 2), ())
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [hne] at hw

/-- Neither the active side nor the logical off-diagonal must be fixed in advance. -/
example {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]
    (side : Bool) (α : I → ZMod p) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ φ : R × (ZMod p × ZMod p) → ℂ)
    (A : Matrix (R × (I → ZMod p)) (R × (I → ZMod p)) ℂ) :
    Supported (reedSolomon α (d + 1) : Set (I → ZMod p))
      (spectatorPush A (pairCutDyad side α hα d ψ φ)) ∧
    ShiftFixed (zeroLabelCode α hα d).toAddSubgroup
      (spectatorPush A (pairCutDyad side α hα d ψ φ)) :=
  ⟨spectatorPush_supported A _ (pairCutDyad_supported side α hα d ψ φ),
    spectatorPush_shiftFixed A _ (pairCutDyad_shiftFixed side α hα d ψ φ)⟩

/-- The two reindexings of a coherent dyad do not change either logical label. -/
example {I R : Type} {p : ℕ} [Fact p.Prime]
    (α : I → ZMod p) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ φ : R × (ZMod p × ZMod p) → ℂ) :
    swapCutOperator (pairCutDyad false α hα d ψ φ) = pairCutDyad true α hα d ψ φ :=
  swapCutOperator_dyad α hα d ψ φ

/-- A spectator-only sign flip changes the off-diagonal, not the diagonal. -/
example :
    let A := spectatorPullback (fun b : Bool => b) (fun b => if b then (-1 : ℂ) else 1)
    let ρ : Matrix (Unit × Bool) (Unit × Bool) ℂ := fun _ _ => 1
    spectatorPush A ρ ((), false) ((), true) = -1 ∧
      spectatorPush A ρ ((), true) ((), true) = 1 := by
  intro A ρ
  have ha : A = spectatorPullback (fun b : Bool => b)
      (fun b => if b then (-1 : ℂ) else 1) := rfl
  rw [ha]
  rw [spectatorPush_pullback, spectatorPush_pullback]
  norm_num [ρ]
