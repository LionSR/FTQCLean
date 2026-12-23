/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DecoderMovement

/-! # Sample distinct physical polynomial-code fibres and their SUM frame -/

open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

namespace FTQCLean.AharonovBenOr.Tests

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def nodes (i : Fin 7) : ZMod 11 := (i.val + 1 : ℕ)

private theorem nodes_injective : Function.Injective nodes := by decide

private theorem nodes_ne_zero (i : Fin 7) : nodes i ≠ 0 := by
  have h : ∀ j : Fin 7, nodes j ≠ 0 := by decide
  exact h i

example : polynomialLabelKet nodes nodes_ne_zero 2 8 (fun _ => 4) = 0 := by
  rw [polynomialLabelKet_constant nodes nodes_injective nodes_ne_zero (by decide)]
  have h : (4 : ZMod 11) ≠ 8 := by decide
  simp [h]

example : polynomialLabelKet nodes nodes_ne_zero 2 8 (fun _ => 8) ≠ 0 := by
  rw [polynomialLabelKet_constant nodes nodes_injective nodes_ne_zero (by decide)]
  simpa only [eq_self, ite_true] using polynomialSampleScale_ne_zero nodes nodes_ne_zero 2

/-- Control 3, target 8 is decoded in the intended SUM output frame
by sampling the physical target word 0 modulo 11, not 8. -/
example :
    encodedPair nodes nodes_ne_zero 2
      (fun x => identityProbe 11 (x.1, (x.2.1, x.2.2 - x.2.1)))
      (((3, 8) : ZMod 11 × ZMod 11), wireWords (fun _ => 3) (fun _ => 0)) =
      polynomialSampleScale nodes nodes_ne_zero 2 ^ 2 := by
  rw [encodedPair_constant_sample nodes nodes_injective nodes_ne_zero (by decide)
    _ (3, 8) (3, 0)]
  have h : (0 : ZMod 11) - 3 = 8 := by decide
  simp [h, identityProbe]

end FTQCLean.AharonovBenOr.Tests
