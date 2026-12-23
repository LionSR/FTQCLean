/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.BasisMarginal

/-!
# Full erasure in the absence of a reference
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

local instance emptyReference : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace BasisCase

theorem outside_univ (ρ : Act Q (side A start) (side A start))
    (a b : GoodPart Q (univ : Finset A) × Wire start Q) :
    outside univ ρ a b = ρ.trace := by
  classical
  have : IsEmpty {j : A // j ∉ (univ : Finset A)} :=
    ⟨fun i => (i.property (mem_univ _)).elim⟩
  let f : BadPart Q (univ : Finset A) ≃ Wire (side A start) Q :=
    { toFun d := (isolate Q start univ).symm (d, a)
      invFun x := (isolate Q start univ x).1
      left_inv d := by simp
      right_inv x := by
        change (isolate Q start univ).symm ((isolate Q start univ x).1, a) = x
        exact (Equiv.symm_apply_eq _).mpr (Prod.ext rfl (Subsingleton.elim _ _)) }
  rw [Subsingleton.elim b a]
  exact Equiv.sum_comp f (fun i => ρ i i)

theorem full_damage (ρ σ : Act Q (side A start) (side A start))
    (h : ρ.trace = σ.trace) (n : Unit → ℕ) (hn : Fintype.card A ≤ n ()) :
    Deviation (oneBlock A) n ρ σ := by
  classical
  refine ⟨univ, ?_, ?_⟩
  · rintro ⟨⟩
    simpa [oneBlock] using hn
  funext x y
  rw [outside_univ, outside_univ, h]

end BasisCase

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
