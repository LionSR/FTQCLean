/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.PolynomialReadout

open FTQCLean.AharonovBenOr

private def depthTwoExample : DitWord (Fin 3) 3 2 :=
  fun i j => show Fin 3 from if i = 0 then 0 else if j = 0 then 1 else 2

example : Word.majority [0, 1, 2] 0 depthTwoExample = 2 := by decide

private def depthTwoMask : Labels 3 2 :=
  fun i j => i = 0 || j = 0

example : Labels.Sparse 1 depthTwoMask := by
  rw [Labels.sparse_succ]
  decide

example : Word.retain 0 depthTwoMask depthTwoExample =
    Word.retain 0 depthTwoMask (Word.repetition 2 2) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

example : Word.majority [0, 1, 2, 3, 4] (0 : Fin 5)
    (Word.repetition (m := 5) 4 3) = 4 := by decide
