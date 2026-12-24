/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.ENat.Lattice

/-!
# The least weight of the elements of one set outside another

The distance of a stabilizer, subsystem or CSS code is the infimum, in `ℕ∞`, of a weight over the
elements of a normalizer that lie outside the stabilizer. A number is below this infimum exactly
when every element of the first set of smaller weight lies in the second (Gottesman, *Surviving
as a Quantum Computer in a Classical World*, Theorem 3.4, p. 50).
-/

namespace ENat

/-- `d` is at most the least weight of the elements with `p` and without `q` exactly when every
element with `p` of weight less than `d` has `q`. -/
theorem natCast_le_iInf_and_not_iff {α : Type*} {p q : α → Prop} {w : α → ℕ} {d : ℕ} :
    (d : ℕ∞) ≤ ⨅ v : {v // p v ∧ ¬ q v}, (w v.val : ℕ∞) ↔ ∀ v, p v → w v < d → q v := by
  rw [le_iInf_iff]
  constructor
  · intro h v hv hw
    by_contra hn
    exact absurd (Nat.cast_le.1 (h ⟨v, hv, hn⟩)) (not_le.2 hw)
  · rintro h ⟨v, hv, hn⟩
    exact Nat.cast_le.2 (not_lt.1 fun hw => hn (h v hv hw))

end ENat
