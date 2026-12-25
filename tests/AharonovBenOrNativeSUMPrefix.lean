/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMHistories

/-! # Native recorded SUM-prefix regressions. -/

open Matrix Finset
open scoped BigOperators Matrix
open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.TwoBlockSumBoundary

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def cols : List (Fin 1) := [0]

private def unmarkedPrefix :
    NativeKrausPattern (addressedSUM (p := 3) cols) (fun _ => Unit) where
  marked := fun _ => false
  replacement := fun _ _ => 0
  supported := by intro i k; exact zero_mem _
  complete := by intro i h; simp at h

example :
    (∑ e, (sequentialSUMOperator unmarkedPrefix (fun _ => unmarkedPrefix) e)ᴴ *
        sequentialSUMOperator unmarkedPrefix (fun _ => unmarkedPrefix) e) = 1 :=
  sequentialSUMOperator_complete unmarkedPrefix (fun _ => unmarkedPrefix)

/-- At odd prime dimension two SUM gates are not their own inverse. -/
example (ψ : Unit × (ZMod 3 × ZMod 3) → ℂ) :
    sumLabels (sumLabels ψ) ((), (1, 0)) = ψ ((), (1, 1)) := by
  have h : (0 : ZMod 3) - (1 + 1) = 1 := by decide
  rw [sumLabels_twice]
  change ψ ((), (1, 0 - (1 + 1))) = _
  rw [h]

example (ψ : Bool × (ZMod 5 × ZMod 5) → ℂ) (r : Bool) :
    sumLabels (sumLabels ψ) (r, (2, 1)) = ψ (r, (2, 2)) := by
  have h : (1 : ZMod 5) - (2 + 2) = 2 := by decide
  rw [sumLabels_twice]
  change ψ (r, (2, 1 - (2 + 2))) = _
  rw [h]

example (α : RepeatedExtraction.Word (Fin 1) 3) (hα : ∀ i, α i ≠ 0)
    (ψ : Bool × (ZMod 3 × ZMod 3) → ℂ) :
    pairSpan (∅ : Finset (Fin 1)) (encodedPair α hα 0 ψ) ≤
      pairSpan univ (encodedPair α hα 0 ψ) :=
  pairSpan_mono_columns _ (empty_subset _)

end
