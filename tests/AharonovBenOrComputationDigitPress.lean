/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Compiler

/-!
# Boundary and execution tests for the supplied code over a second alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open CircuitCode DigitPress

#check Definition20.theorem14_selected_hardware_executable
#check Definition20.theorem14_selected_programs
#check DigitPress.protected_script
#check DigitPress.machine
#check DigitPress.terminals
#check DigitPress.Installed.delivered
#check DigitPress.raw_digits
#check DigitPress.flag_grow
#check DigitPress.vacant
#check Press.Delivery.resources
#check Press.Delivery.install

/-- Only the first gate on each of the two branches sees a raw pin. -/
example (u : Net G J A B) (v : Net G J B C) (w : Net G J X Y) :
    flag ((u.thenDo v).both w) true =
      ((flag u true).thenDo (flag v false)).both (flag w true) := by
  rw [flag, flag]

/-- Every vote takes five pins and produces one. Treating a row of
votes as width preserving would change the physical incidence graph. -/
example (x : Q) :
    let a := CircuitCode.Wiring.gate (G := Stored.alphabet x) Stored.Op.vote
    CircuitCode.Wiring.Band 5 1 1 (fun _ => a) 2 (a.copies 1) ∧
    ¬ CircuitCode.Wiring.Band 5 5 1 (fun _ => a) 2 (a.copies 1) := by
  intro a
  have ha : CircuitCode.Wiring.Band 5 1 1 (fun _ => a) 2 (a.copies 1) :=
    CircuitCode.Wiring.Band.uniform (p := a) (Fintype.card_fin 5) Fintype.card_unit rfl 1
  refine ⟨ha, fun h => ?_⟩
  have e := ha.outputs.symm.trans h.outputs
  omega

/-- An empty input can use the unprimed calibration. For actual pins
even the identity classical conversion destroys off-diagonal entries. -/
example (x y : Wire A Q) (h : x ≠ y) :
    let I := KrausFamily.single (1 : Act Q A A)
    (InputMap.first I (some (fun _ => id))).map ≠ (InputMap.first I none).map := by
  intro I he
  let M := Matrix.single x y (1 : ℂ)
  have hc : (InputMap.recode (A := A) (Q := Q) (fun _ => id)).map M x y = 0 := by
    simp [InputMap.recode, InputMap.value, M, KrausFamily.map_apply, Matrix.sum_apply,
      Matrix.conjTranspose_single, Matrix.single_apply, ite_and, h]
  have hi := congrArg (fun L : Act Q A A →ₗ[ℂ] Act Q A A => L M x y) he
  dsimp only [InputMap.first, I] at hi
  rw [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single,
    Matrix.conjTranspose_one, one_mul, one_mul, mul_one, mul_one, hc] at hi
  simp [M] at hi

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
