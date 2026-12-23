/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.CoefficientField
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Matrix

/-!
# The polynomial-time subfield of the complex numbers
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

def polyField : Subfield ℂ where
  carrier := {z | PolyNumber z}
  zero_mem' := PolyNumber.zero
  one_mem' := PolyNumber.one
  add_mem' := fun h g => PolyNumber.add h g
  mul_mem' := fun h g => PolyNumber.mul h g
  neg_mem' := fun h => PolyNumber.neg h
  inv_mem' := fun _ h => PolyNumber.inv h

theorem polyField_star : ∀ z ∈ polyField, star z ∈ polyField :=
  fun _ h => PolyNumber.starred h

theorem algebraicField_le : algebraicField ≤ polyField :=
  fun _ h => PolyNumber.algebraic h

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
