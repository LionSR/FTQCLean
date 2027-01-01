/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.Zhao1152Distance
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoExact

/-! Regression checks for the exact parameters of Zhao et al., Table A1, P = 96. -/

open ApmZhaoTableA1 ApmZhaoTableA1.Scan

example : Fintype.card Site = 1152 ∧ css.toStabCode.numLogical = 580 ∧
    css.xDistance = 12 ∧ css.zDistance = 12 ∧ css.toStabCode.distance = 12 :=
  ⟨card_qubits, numLogical_eq, xDistance_eq, zDistance_eq, distance_eq_twelve⟩

example : QCode.HasParams (X := fun _ : Site => F2) css.toStabCode.codeSpace (2 ^ 580) 12 :=
  parameters

example : QCode.Corrects css.toStabCode.codeSpace
    (siteErrors (fun _ : Site => F2) 5 : Set (Matrix (Site → F2) (Site → F2) ℂ)) :=
  (corrects_iff 5).mpr le_rfl

example : ¬ QCode.Corrects css.toStabCode.codeSpace
    (siteErrors (fun _ : Site => F2) 6 : Set (Matrix (Site → F2) (Site → F2) ℂ)) :=
  mt (corrects_iff 6).mp (by decide)

example : QCode.Corrects css.toStabCode.codeSpace (erasureErrors (fun _ : Site => F2) 11) :=
  (erasures_iff 11).mpr le_rfl

example : ¬ QCode.Corrects css.toStabCode.codeSpace (erasureErrors (fun _ : Site => F2) 12) :=
  mt (erasures_iff 12).mp (by decide)

-- The older affine maps give a different code of the same length.
example : ApmZhao1152.css.toStabCode.distance < css.toStabCode.distance := by
  rw [ApmZhao1152.distance_eq_six, distance_eq_twelve]
  norm_num
