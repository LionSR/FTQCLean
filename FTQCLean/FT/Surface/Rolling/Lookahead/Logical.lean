/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Read
import FTQCLean.FT.Surface.Trellis.RowContrast.Product

/-!
# Every horizontal readout row exchanges the two outputs

The exchange holds on arbitrary raw words, even off the code.
It is a property of the deployed syndrome-based readout. The
d horizontal rows give d disjoint independent fault masks.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {m : ℕ} (i : Fin (m + 1))

def loc : Fin (m + 1) ↪ SurfaceQubit m :=
  ⟨fun j => .inl (i,j),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

def line : PatchWord m :=
  Sum.elim (fun q => if q.1 = i then 1 else 0) 0

theorem distinct {j : Fin (m + 1)} (h : i ≠ j) :
    Disjoint (region (loc i)) (region (loc j)) := by
  apply disjoint_left.mpr
  intro e a b
  obtain ⟨u,_,rfl⟩ := mem_map.mp a
  obtain ⟨v,_,f⟩ := mem_map.mp b
  exact h (Prod.mk.inj (Sum.inl.inj f.symm)).1

theorem logical : (readProblem m).H *ᵥ line i = 0 ∧ surfaceZLogRight m ⬝ᵥ line i = 1 := by
  constructor
  · change HZ m m *ᵥ line i = 0
    funext ⟨a,t⟩
    rw [HZ_mulVec_inl _ (fun _ => rfl), openRepCheck_mulVec_apply]
    exact CharTwo.add_self_eq_zero _
  simp [line, surfaceZLogRight, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem exchange (S : Finset (SurfaceQubit m)) :
    F2.indicator (change (region (loc i)) S) = F2.indicator S + line i := by
  have h : F2.support (line i) = region (loc i) := by
    ext q
    rcases q with ⟨a,t⟩|v
    · rw [F2.mem_support]
      constructor
      · intro ha
        have e : a = i := by
          by_contra ne
          simp [line, ne] at ha
        subst a
        exact mem_map.mpr ⟨t,mem_univ _,rfl⟩
      intro hm
      obtain ⟨j,_,e⟩ := mem_map.mp hm
      have h : i = a := (Prod.mk.inj (Sum.inl.inj e)).1
      simp [line, h]
    simp [line, region, loc]
  rw [← F2.indicator_support (line i), h]
  funext q
  by_cases a : q ∈ region (loc i)
  · by_cases t : q ∈ S <;> simp [F2.indicator, here _ _ a, a, t, CharTwo.add_self_eq_zero]
  simp [F2.indicator, away _ _ a, a]

theorem report (y : PatchWord m) :
    Readout.decoded (y + line i) = Readout.decoded y + 1 := by
  obtain ⟨h,k⟩ := logical i
  rw [Readout.decoded, Readout.decoded, readOutcome, readOutcome,
    Matrix.mulVec_add, h, add_zero, add_right_comm y, dotProduct_add, k]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read
