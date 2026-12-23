/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.DecodedTailCompleteness

/-! # Regressions for the complete decoded polynomial recovery instrument -/

open FTQCLean.AharonovBenOr
open FactoryDecodedTailCompleteness FactoryTerminalPhysicalWait
open Matrix
open scoped Matrix

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def nodes (i : Fin 7) : ZMod 11 := (i.val + 1 : ℕ)

-- Different encoded logical labels really are orthogonal, rather than
-- each being separately normalized while their cross term is dropped.
example :
    (∑ x : Fin 7 → ZMod 11, star (polynomialLabelKet nodes
      (show ∀ i, nodes i ≠ 0 by decide) 2 0 x) *
        polynomialLabelKet nodes (show ∀ i, nodes i ≠ 0 by decide) 2 1 x) = 0 := by
  have he := polynomialLabel_gram nodes (show Function.Injective nodes by decide)
    (show ∀ i, nodes i ≠ 0 by decide) (d := 2) (by decide)
  have h := congrArg (fun M : Matrix (ZMod 11) (ZMod 11) ℂ => M 0 1) he
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    zero_ne_one, ite_false] using h

private def selectBit (e : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun r s => if r = e ∧ s = e then 1 else 0

private theorem selectBit_isTP : (⟨Bool, selectBit⟩ : KrausFamily Bool Bool).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext r s
  cases r <;> cases s <;>
    norm_num [KrausFamily.effect, Matrix.sum_apply, Fintype.sum_bool, Matrix.mul_apply,
      Matrix.conjTranspose_apply, selectBit, Matrix.one_apply]

-- The logical coherence in a non-diagonal operator survives forgetting
-- both genuinely distinct reference outcomes.
example :
    (∑ r : Bool, (reportedReference selectBit (fun _ => ()) ()).map
      (Matrix.of fun _ _ => (1 : ℂ)) (r, true) (r, false)) = 2 := by
  rw [unobservedReference_logicalEntry selectBit selectBit_isTP]
  norm_num [Fintype.sum_bool]

-- The same coherence cannot be counted twice by duplicating the fine
-- outcomes: the duplicated family fails the trace-preservation test.
example : ¬ (⟨Bool × Bool, fun e => selectBit e.1⟩ : KrausFamily Bool Bool).IsTP := by
  intro h
  have he := congrArg (fun M : Matrix Bool Bool ℂ => M true true)
    (KrausFamily.isTP_iff_effect_eq_one.mp h)
  norm_num [KrausFamily.effect, Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.mul_apply, Matrix.conjTranspose_apply, selectBit, Matrix.one_apply] at he
  rw [Fintype.sum_prod_type (fun c : Bool × Bool =>
    if c.1 = true then if c.1 = true then (1 : ℂ) else 0 else 0)] at he
  norm_num [Fintype.sum_bool] at he
