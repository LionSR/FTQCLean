/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TargetPairCompleteness

/-! # Regressions for physical and conditional wait completeness -/

open Matrix
open scoped Matrix
open FTQCLean.AharonovBenOr
open FactoryTargetPairCompleteness FactoryTerminalPhysicalWait JointPhaseExtractionFault

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : DecidableEq (OtherPorts (Fin 7) 11) := inferInstance
local instance : DecidableEq (JointExtractionFault.Output (Fin 7) 11) := inferInstance
local instance : DecidableEq (Bool × OtherPorts (Fin 7) 11) := inferInstance
local instance : DecidableEq
    ((Bool × OtherPorts (Fin 7) 11) × JointExtractionFault.Output (Fin 7) 11) := inferInstance

private noncomputable def waitTest : KrausFamily (ZMod 11) (ZMod 11) :=
  KrausFamily.single (1 : Matrix (ZMod 11) (ZMod 11) ℂ)

private theorem waitTest_complete : waitTest.IsTP :=
  KrausFamily.IsUnitary.isTP (KrausFamily.isUnitary_single (one_mem _))

-- The complete wait leaves the existing reference and both banks present.
example : (waitFamily (R := Bool) (6 : Fin 7) waitTest).IsTP :=
  waitFamily_isTP 6 waitTest_complete

-- This checks the conditional cross term for two different input
-- columns, not just the output norm on a product state.
example (tag : JointExtractionFault.Raw (Fin 7) 11 × JointExtractionFault.Raw (Fin 7) 11)
    (v w : (Bool × OtherPorts (Fin 7) 11) × JointExtractionFault.Output (Fin 7) 11 → ℂ) :
    (∑ i : waitTest.Index, star (CompiledRecoveryAttachment.selectBoth 11 tag.1 tag.2
        ((waitFamily (R := Bool) (6 : Fin 7) waitTest).op i *ᵥ v)) ⬝ᵥ
      CompiledRecoveryAttachment.selectBoth 11 tag.1 tag.2
        ((waitFamily (R := Bool) (6 : Fin 7) waitTest).op i *ᵥ w)) =
      star (CompiledRecoveryAttachment.selectBoth 11 tag.1 tag.2 v) ⬝ᵥ
        CompiledRecoveryAttachment.selectBoth 11 tag.1 tag.2 w :=
  waitBank_sum_dot 6 waitTest_complete tag v w

example (x y : JointExtractionFault.Output (Fin 7) 11) :
    waitPort (p := 11) (6 : Fin 7) (1 : Matrix (ZMod 11) (ZMod 11) ℂ) x y =
      (1 : Matrix (JointExtractionFault.Output (Fin 7) 11)
        (JointExtractionFault.Output (Fin 7) 11) ℂ) x y := by
  rw [map_one]
