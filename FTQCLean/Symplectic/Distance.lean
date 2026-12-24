/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Weight

/-!
# The distance of a subspace of the symplectic space

The distance condition of a stabilizer code depends only on the symplectic vectors of its
stabilizer, not on the signs (Gottesman, Theorem 3.4). `Symp.DistGE V d` is this condition for a
subspace `V` of the symplectic space over any field. For a stabilizer code it is
`StabCode.DistGE` (`StabCode.distGE_iff_frame`), and for the true `GF(q)` codes it is
`FieldStabCode.DistGE` and `EvenFieldStabCode.DistGE`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 3.4.
-/

namespace Symp

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq K]

/-- **The subspace `V` has distance at least `d`**: every element of its dual (the normalizer) of
weight less than `d` lies in `V` (Gottesman, Theorem 3.4, in symplectic form). -/
def DistGE (V : Submodule K (Symp ι K)) (d : ℕ) : Prop :=
  ∀ v ∈ dual V, weight v < d → v ∈ V

/-- A distance at least `d` is at least every smaller number. -/
theorem DistGE.anti {V : Submodule K (Symp ι K)} {d d' : ℕ} (h : DistGE V d) (hd : d' ≤ d) :
    DistGE V d' :=
  fun v hv hw => h v hv (lt_of_lt_of_le hw hd)

end Symp
