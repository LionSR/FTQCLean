/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityReserveReport

/-! # Classical report versus raw record -/

namespace FTQCLean.AharonovBenOr.Cat.Equality
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def record (a : ZMod 3) : Record (Fin 1) 3 := fun _ => a
private def accept : Finset (Record (Fin 1) 3) := {record 0}
private def shift (r : Record (Fin 1) 3) : Record (Fin 1) 3 := r + record 1
private def erase (_ : Record (Fin 1) 3) : Record (Fin 1) 3 := record 0

example : record 0 ∈ reportAccepted 3 accept id := by decide
example : record 0 ∉ reportAccepted 3 accept shift := by decide
example : record 2 ∈ reportAccepted 3 accept shift := by decide
example : record 0 ∈ reportAccepted 3 accept erase := by decide
example : record 1 ∈ reportAccepted 3 accept erase := by decide
example : record 0 ≠ record 1 ∧ erase (record 0) = erase (record 1) := by decide

end FTQCLean.AharonovBenOr.Cat.Equality
