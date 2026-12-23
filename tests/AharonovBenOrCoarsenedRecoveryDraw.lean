/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.CoarsenedRecoveryDraw

/-! Regression tests for one realized microscopic draw and shared child addresses. -/

open Finset
open FTQCLean.AharonovBenOr

private def distinct : ChildClock 2 (Fin 2) 1 := fun i => some i
private def reused : ChildClock 2 (Fin 2) 1 := fun _ => some 0
private def padded : ChildClock 2 (Fin 2) 1 := fun i => if i = 0 then some 0 else none

example : (ChildClock.coarseDraw (Function.Embedding.refl (Fin 2)) 1 distinct {0}).card = 1 := by
  decide

-- Two marked coarse addresses do not witness two microscopic faults.
example : (ChildClock.coarseDraw (Function.Embedding.refl (Fin 2)) 1 reused {0}).card = 2 := by
  decide

example : (ChildClock.coarseDraw (Function.Embedding.refl (Fin 2)) 1 padded {0}).card = 1 := by
  decide

private def nested : ChildClock 2 (Fin 3) 2 := fun i j =>
  if i = 0 then some j.castSucc else if j = 0 then some 2 else none

-- Only the first child is nonsparse: the other child's padding is not a fault.
example :
    (ChildClock.coarseDraw (Function.Embedding.refl (Fin 2)) 1 nested {0, 1, 2}).card = 1 := by
  decide

-- The shared child occupies a different address in the adjacent window.
example :
    (0 : Fin 2) ∈ ChildClock.coarseDraw (Function.Embedding.refl (Fin 2)) 1 distinct {0} ↔
      (1 : Fin 2) ∈ ChildClock.coarseDraw (m := 2) (r := 0) (Function.Embedding.refl (Fin 2)) 1
        ((fun i => some i.rev) : ChildClock 2 (Fin 2) 1) {0} := by
  apply ChildClock.mem_coarseDraw_iff_of_sharedChild
  rfl
