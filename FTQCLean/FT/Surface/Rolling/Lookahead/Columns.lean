/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Mandatory
import FTQCLean.FT.Surface.Rolling.Lookahead.Cylinders

/-!
# Each advancing stage has exactly d independent opportunities

Use a bijection with the reserved times, with no dependence
on the sampled faults. Distinct stages address different checks.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open Wiring ToggleLaw

variable {m b n : ℕ} (size : n + 2 * (b + 2) = m + 1)

def anchor (k : Fin n) : RZ m m :=
  detector ⟨b + 2 + k.val,by omega⟩

theorem address (k : Fin n) : target m b k.val = Pi.single (anchor size k) 1 :=
  target_eq _ (by omega)

noncomputable def clock (k : Fin n) :
    Fin (m + 1) ≃ ↥(box (rounds m) b (m + 1) k.val) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact box_card ((tick_mono k.isLt).trans (room size)))).symm

noncomputable def column (k : Fin n) : Fin (m + 1) ↪ Site m where
  toFun j := (square m).readAt (clock size k j).val (anchor size k)
  inj' := fun _ _ h => (clock size k).injective
    (Subtype.ext (distinct (square m) (anchor size k) h))

theorem fixed (k : Fin n) : Disjoint (region (column size k)) (pins m b n) := by
  apply disjoint_left.mpr
  intro e h
  obtain ⟨j,_,rfl⟩ := mem_map.mp h
  exact separate_pins _ _

theorem apart (i j : Fin n) (ne : i ≠ j) :
    Disjoint (region (column size i)) (region (column size j)) := by
  apply disjoint_left.mpr
  intro e h g
  obtain ⟨u,_,rfl⟩ := mem_map.mp h
  obtain ⟨v,_,q⟩ := mem_map.mp g
  have a : anchor size j = anchor size i :=
    Sum.inl.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj q)).2)
  exact ne (Fin.ext (Nat.add_left_cancel (congrArg (fun z => z.2.val) a.symm)))

theorem full_iff (S : Finset (Site m)) :
    Full m b n (reported (square m) S) ↔ ∀ i ∈ (univ : Finset (Fin n)),
      ∃ j, column size i j ∈ S := by
  constructor
  · intro h i _
    obtain ⟨t,ht,c,hc,hf⟩ := h i.val i.isLt
    have e : c = anchor size i := by
      rw [address size i] at hc
      by_contra ne
      simp [Pi.single_eq_of_ne ne] at hc
    subst c
    obtain ⟨j,hj⟩ := (clock size i).surjective ⟨t,ht⟩
    refine ⟨j,?_⟩
    change (square m).readAt (clock size i j).val _ ∈ S
    rw [hj]
    exact hf
  intro h k hk
  let i : Fin n := ⟨k,hk⟩
  obtain ⟨j,hj⟩ := h i (mem_univ _)
  refine ⟨_,(clock size i j).property,anchor size i,?_,hj⟩
  change target m b i.val _ = 1
  rw [address size i, Pi.single_eq_same]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
