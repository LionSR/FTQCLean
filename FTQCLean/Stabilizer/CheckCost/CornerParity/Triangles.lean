/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Cut

/-!
# Counting triangles through a single high-load site

The three two-bit labels of a clean triangle are all different
across the whole register. Either another site pays for one of
them, or a distinguished site pays two pairs across a specified
cut. Choose a largest syndrome there to minimize the cut size.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {U : Finset ι}

omit [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem widest_attained (g : κ → Symp ι F2) (i : ι) :
    ∃ t, #(labels g (i, t)) = widest g i := by
  unfold widest
  rcases max_choice #(labels g (i, 0)) (max #(labels g (i, 1)) #(labels g (i, 2))) with h | h
  · exact ⟨0, h.symm⟩
  rw [h]
  rcases max_choice #(labels g (i, 1)) #(labels g (i, 2)) with h | h
  · exact ⟨1, h.symm⟩
  exact ⟨2, h.symm⟩

private theorem hits_le (hu : Clean g U) (E : Finset (Finset κ)) :
    (∑ i ∈ triangles g U, #(hits g E i)) ≤ #E := by
  rw [← card_sigma (σ := fun _ => Fin 3)]
  apply card_le_card_of_injOn (fun x : Σ _ : ι, Fin 3 => labels g (x.1, x.2))
  · exact fun _ hx => (mem_filter.mp (mem_sigma.mp hx).2).2
  rintro ⟨i, u⟩ hi ⟨j, v⟩ hj he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.unique (i, u) (j, v)
    (mem_filter.mp (mem_sigma.mp hi).1).1 (mem_filter.mp (mem_sigma.mp hj).1).1 he)
  rfl

/-- Triangle labels which can be supplied away from `p`. -/
def elsewhere (g : κ → Symp ι F2) (U : Finset ι) (p : ι) :=
  (univ.erase p).biUnion (supply g U)

private theorem triangle_cost (hu : Clean g U) (ho : ∀ j k, form (g j) (g k) = 0)
    (p : ι) (t : Fin 3) {i : ι} (hi : i ∈ triangles g U) :
    2 ≤ #(hits g (bridges g p t) i) + 2 * #(hits g (elsewhere g U p) i) := by
  obtain ⟨hi, hl⟩ := mem_filter.mp hi
  by_cases hh : (hits g (elsewhere g U p) i).Nonempty
  · have := card_pos.mpr hh
    omega
  have h (s : Fin 3) {j k : κ} (he : labels g (i, s) = {j, k}) (hc : cross g i j k ≠ 0) :
      cross g p j k ≠ 0 := by
    obtain ⟨a, ha, hx⟩ := another g ho hc
    by_cases hp : a = p
    · exact hp ▸ hx
    exfalso
    apply hh
    refine ⟨s, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [he]
    refine mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨hp, mem_univ _⟩, supplied hx fun hU u h' => ?_⟩
    exact ha (Prod.mk.inj (hu.unique _ _ hi hU (he.trans h'))).1.symm
  obtain ⟨a, b, c, hx, hz, hy, h₁, h₂, h₃⟩ := triangle_vertices hu hi hl
  exact (two_bridges t hx hz hy (h 0 hx h₁) (h 1 hz h₂) (h 2 hy h₃)).trans (Nat.le_add_right _ _)

/-- **One-cut bound.** It applies to every site and includes a
charge for every corner that is allowed to be repeated elsewhere. -/
theorem triangle_cut (hu : Clean g U) (ho : ∀ j k, form (g j) (g k) = 0) (p : ι) :
    2 * #(triangles g U) ≤ narrow g p * (siteLoad g p - narrow g p) +
      2 * ∑ i ∈ univ.erase p, #(supply g U i) := by
  obtain ⟨t, ht⟩ := widest_attained g p
  have hh := sum_le_sum (s := triangles g U) fun _ hi => triangle_cost hu ho p t hi
  rw [sum_const, smul_eq_mul, mul_comm _ 2, sum_add_distrib, ← mul_sum] at hh
  apply hh.trans
  apply Nat.add_le_add
  · apply (hits_le hu _).trans
    apply (bridges_bound g p t).trans
    rw [ht, narrow, Nat.sub_sub_self (widest_le g p), mul_comm]
  exact Nat.mul_le_mul_left _ ((hits_le hu _).trans card_biUnion_le)

end Symp.Checks.Corners
