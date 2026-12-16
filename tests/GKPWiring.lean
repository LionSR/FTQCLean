/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean

/-! # GKP lattices and stabilizer codes through the library import -/

example (L : GKP.Lattice Unit) (i j : Unit ⊕ Unit) :
    Symp.form (L.gen i) (L.dualGen j) = if i = j then 1 else 0 :=
  L.form_dualGen i j

example (C : GKP.Code Unit) :
    (C.carrier.toAddSubgroup.relIndex (GKP.symplecticDual C.carrier).toAddSubgroup : ℝ) =
      C.gen.det ^ 2 :=
  C.relIndex_eq_det_sq

example : (GKP.squareCode (Fin 2) 3 (by decide)).numLevels = 9 := by
  norm_num [GKP.squareCode_numLevels]

example :
    GKP.DistGE (FiveQubit513.cyclic.gkpConcat GKP.hexCode) (Real.sqrt (Real.sqrt 3)) :=
  GKP.fiveQubit_hexConcat_distGE

example :
    Qutrit312.code.gkp.toAddSubgroup.relIndex
        (GKP.symplecticDual Qutrit312.code.gkp).toAddSubgroup = 9 :=
  GKP.qutrit312_relIndex
