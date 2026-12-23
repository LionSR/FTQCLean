/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityReserve

/-! # Raw-record-controlled reserve routing regressions -/

namespace FTQCLean.AharonovBenOr.Cat.Equality

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def record (a : ZMod 3) : Record (Fin 1) 3 := fun _ => a
private def firstCat : Candidate (Fin 2) 3 := fun i => if i = 0 then 1 else 2
private def reserveCat : Candidate (Fin 2) 3 := fun i => if i = 0 then 2 else 0
private def accepted : Finset (Record (Fin 1) 3) := {record 0}

example : (reserveRoute 3 accepted (record 0) (firstCat, reserveCat)).1 0 = 1 := by decide
example : (reserveRoute 3 accepted (record 0) (firstCat, reserveCat)).2 1 = 0 := by decide
example : (reserveRoute 3 accepted (record 1) (firstCat, reserveCat)).1 0 = 2 := by decide
example : (reserveRoute 3 accepted (record 2) (firstCat, reserveCat)).2 1 = 2 := by decide
example : record 1 ≠ record 2 := by decide

end FTQCLean.AharonovBenOr.Cat.Equality
