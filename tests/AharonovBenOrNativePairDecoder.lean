/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.CleanDecoder

/-! Regression tests for coordinate changes and coherent records. -/

open Matrix
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr.NativeCleanStack
open FTQCLean.Location.DecodedCutSpan

noncomputable section

private def copyRecord : (Bool → ℂ) →ₗ[ℂ] (Bool × Bool → ℂ) where
  toFun u x := if x.1 = x.2 then u x.1 else 0
  map_add' u v := by
    funext x
    by_cases h : x.1 = x.2 <;> simp [h]
  map_smul' z u := by
    funext x
    by_cases h : x.1 = x.2 <;> simp [h]

private def pairTestFlip : Bool ≃ Bool := Equiv.swap false true

-- First and second records are not accidentally interchanged across the swap.
example : bindReindexed copyRecord pairTestFlip copyRecord (fun _ => Complex.I)
    (true, false, true) = Complex.I := by
  simp [bindReindexed_apply, copyRecord, pairTestFlip]

example : bindReindexed copyRecord pairTestFlip copyRecord (fun _ => Complex.I)
    (true, true, true) = 0 := by
  simp [bindReindexed_apply, copyRecord, pairTestFlip]

private def ψ : Bool → ℂ := Pi.single true 1

private def a : Bool × Bool → ℂ := fun x => ψ x.1 * if x.2 then 1 else Complex.I
private def b : Bool × Bool → ℂ := fun x => ψ x.1 * if x.2 then 1 else -Complex.I

-- Equal diagonal masses but different record phases cancel the cross dyad.
example : crossGram a b = 0 := by
  ext x y
  cases x <;> cases y <;>
    simp [crossGram, a, b, ψ, Complex.I_mul_I]

example : a ∈ ray ψ := ⟨fun x => if x then 1 else Complex.I, rfl⟩
example : b ∈ ray ψ := ⟨fun x => if x then 1 else -Complex.I, rfl⟩

-- The physical coordinate change exchanges the two polynomial words only.
example [Fact (Nat.Prime 3)] (a b : Unit → ZMod 3) (r : Bool) :
    activeSwap (a, r, b) = (b, r, a) := rfl

-- In the exact addressed coordinates the Gram trace is preserved even
-- for two distinct inputs with a nontrivial spectator reference register.
example [Fact (Nat.Prime 3)]
    (u v : Bool × FTQCLean.AharonovBenOr.TwoBlockSumBoundary.WordPair Unit 3 → ℂ) :
    (dyad (firstCut u) (firstCut v)).trace = (dyad u v).trace :=
  firstCut_trace u v
