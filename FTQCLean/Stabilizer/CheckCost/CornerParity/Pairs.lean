/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.TwoSites
import FTQCLean.Stabilizer.CheckCost.CornerParity.Peak

/-!
# Retaining a second site in the triangle count

Keep the two largest loads rather than charging all sites
separately. Only the remaining sites are charged by a moment.
The visible dimension `q` bounds the pair supply at both selected
sites together. Here `X` is the largest excess away from the peak.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode.Work

/-- The peak profile together with a joint count at two sites. -/
structure PairProfile (k e q L B z X : ℕ) : Prop extends CornerProfile k e q L B z where
  next : X ≤ L
  part : X ≤ B
  other : 9 * k ≤ L ^ 2 + X * B + 24 * e
  joint : 882 * k + (7 * q - 3 * X) ^ 2 ≤
    147 * q ^ 2 + 98 * (B - X) ^ 2 + 2352 * e + 126 * q

namespace PairProfile

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q k e : ℕ}
  {a : Fin q → Symp ι F2} {U : Finset ι} {p : ι}

private theorem union_supply (hu : Clean a U) (ho : ∀ j l, form (a j) (a l) = 0)
    (p i : ι) :
    3 * #(triangles a U) ≤ #(supply a U p ∪ supply a U i) +
      ∑ j ∈ (univ.erase p).erase i, #(supply a U j) := by
  have hs : univ.biUnion (supply a U) ⊆
      (supply a U p ∪ supply a U i) ∪ ((univ.erase p).erase i).biUnion (supply a U) := by
    intro x hx
    obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hx
    rcases eq_or_ne j p with rfl | hp
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl hj')))
    rcases eq_or_ne j i with rfl | hi
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr hj')))
    exact mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨j, mem_erase.mpr ⟨hi, mem_erase.mpr ⟨hp, hj⟩⟩, hj'⟩))
  exact (charge_union hu ho).trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))

private theorem adjust (i : ι) :
    (7 * q - 3 * excess a i) ^ 2 ≤ (7 * q - 3 * siteLoad a i) ^ 2 + 126 * q := by
  let u := 7 * q - 3 * excess a i
  let v := 7 * q - 3 * siteLoad a i
  have h : u ≤ v + 9 := by unfold u v excess; omega
  have hh : u + v ≤ 14 * q := by unfold u v; omega
  change u ^ 2 ≤ v ^ 2 + 126 * q
  nlinarith only [Nat.mul_le_mul_right (u + v) h, hh]

theorem of_peak (hu : Clean a U) (ho : ∀ j l, form (a j) (a l) = 0)
    (hp : ∀ i, siteLoad a i ≤ siteLoad a p) (hk : k ≤ #(triangles a U) + e)
    (hg : 9 * Fintype.card ι + 6 * (∑ i, excess a i) ≤
      9 * #(triangles a U) + 3 * #(light a 1) + 6 * #(light a 2) + 15 * e)
    (f : CornerProfile k e q (siteLoad a p) (∑ j ∈ univ.erase p, excess a j) (narrow a p)) :
    ∃ X, PairProfile k e q (siteLoad a p) (∑ j ∈ univ.erase p, excess a j) (narrow a p) X := by
  let B := ∑ j ∈ univ.erase p, excess a j
  have hsum : excess a p + B = ∑ j, excess a j := add_sum_erase _ _ (mem_univ _)
  by_cases hb : B = 0
  · have hm : 9 * k ≤ siteLoad a p ^ 2 + 24 * e := by
      simpa only [← show B = ∑ j ∈ univ.erase p, excess a j from rfl, hb,
        zero_pow (by decide : 2 ≠ 0), add_zero] using f.moment
    refine ⟨0, f, Nat.zero_le _, Nat.zero_le _, by simpa, ?_⟩
    simp only [mul_zero, tsub_zero]
    nlinarith only [hm, Nat.pow_le_pow_left f.load 2, Nat.zero_le q, Nat.zero_le (B ^ 2)]
  obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.erase p) (excess a)
    (nonempty_of_sum_ne_zero hb)
  let X := excess a i
  let S := (univ.erase p).erase i
  have hx : X + (∑ j ∈ S, excess a j) = B := add_sum_erase _ (excess a) hi
  refine ⟨X, f, (Nat.sub_le _ _).trans (hp i), by change X ≤ B; omega, ?_, ?_⟩
  · have ho' : (∑ j ∈ univ.erase p, excess a j ^ 2) ≤ X * B := by
      unfold B
      rw [mul_sum]
      exact sum_le_sum fun j hj => by rw [sq]; exact Nat.mul_le_mul_right _ (hmax j hj)
    have hm := off_moment hu p
    have hc := charge hu ho
    rw [← add_sum_erase _ _ (mem_univ p)] at hc
    have ht := supply_le a U p
    change 9 * k ≤ _ + X * B + _
    unfold B at *
    omega
  have hD : (∑ j ∈ S, excess a j ^ 2) ≤ (B - X) ^ 2 := by
    rw [← hx, Nat.add_sub_cancel_left]
    exact sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _
  have hm := moment_on hu S
  have hc := union_supply hu ho p i
  have ht := TwoSites.union_bound a U p i
  rw [Fintype.card_fin] at ht
  have he := adjust (a := a) i
  change 882 * k + (7 * q - 3 * X) ^ 2 ≤ 147 * q ^ 2 + 98 * (B - X) ^ 2 + 2352 * e + 126 * q
  unfold S at *
  unfold X at *
  omega

end PairProfile

end StabCode.Work
