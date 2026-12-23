/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecoveryTraceNorm

/-! A physical two-wire word pair with a separate two-state reference. -/

open Matrix FTQCLean.AharonovBenOr.TwoBlockSumBoundary FTQCLean.KrausRecordTraceNorm
open scoped Matrix

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private abbrev W := WordPair (Fin 1) 2
private noncomputable def ix : Fin (Fintype.card (Bool × W)) ≃ Bool × W :=
  (Fintype.equivFin (Bool × W)).symm

example (M : Matrix W W ℂ) (v : Bool × W → ℂ) :
    (referenced ix ix M) *ᵥ (v ∘ ix) = (onPair M v) ∘ ix :=
  referenced_mulVec_eq_onPair ix M v

-- A reference flip is not available even if the physical gate is nondiagonal.
example (M : Matrix W W ℂ) (x y : W) :
    referenced ix ix M (ix.symm (true, x)) (ix.symm (false, y)) = 0 := by
  simp [referenced_apply]

-- The system contraction does not delete the entries within one reference slice.
example (M : Matrix W W ℂ) (x y : W) :
    referenced ix ix M (ix.symm (true, x)) (ix.symm (true, y)) = M x y := by
  simp [referenced_apply]
