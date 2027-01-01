/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.SUMInstrument

/-! # Exact controls for complete SUM-stage instruments -/

open Matrix Finset
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

namespace FTQCLean.AharonovBenOr

private def flag (b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun i => if i = b then 1 else 0

private theorem flag_complete : ∑ b, (flag b)ᴴ * flag b = 1 := by
  ext i j
  cases i <;> cases j <;> simp [flag]

-- The full instrument preserves a cross pairing, not just real norms.
example (v w : Bool → ℂ) :
    (∑ b, star ((flag b).mulVec v) ⬝ᵥ (flag b).mulVec w) = star v ⬝ᵥ w :=
  sum_mulVec_cross flag flag_complete v w

-- Dropping an allowed output is not valid even for a basis input.
example :
    star ((flag false).mulVec (fun b => if b then 1 else 0)) ⬝ᵥ
      (flag false).mulVec (fun b => if b then 1 else 0) = 0 := by
  simp [flag, Matrix.mulVec, dotProduct]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example :
    wireWordsEquiv (I := Fin 2) (p := 5) (![1, 2], ![3, 4]) (some (), 1) = 4 := by
  decide +kernel

-- The second visit to column zero remains a separate location,
-- but its two physical ports project to the same one column.
example :
    ((addressedSUM (p := 5) ([0, 0, 1] : List (Fin 2)))[1]).ports.image Prod.snd =
      ({0} : Finset (Fin 2)) := by
  decide +kernel

end FTQCLean.AharonovBenOr
