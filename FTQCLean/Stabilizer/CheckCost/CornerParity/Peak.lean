/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Profile
import FTQCLean.Stabilizer.CheckCost.CornerParity.Triangles

/-!
# Separating the largest site from the remaining work

A site of maximum load `L` contributes at most `L²/3` pairs
and constrains completely covered triangles via its narrowest
class. The rest of the work is charged both by its square and
by the product with the peak load.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode.Work

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q k e : ℕ}
  {a : Fin q → Symp ι F2} {U : Finset ι}

/-- Convert the two triangle counts, the sublist work and the
parity bound into the purely numerical profile. -/
theorem CornerProfile.of_peak (hu : Clean a U) (ho : ∀ j k, form (a j) (a k) = 0)
    (p : ι) (hp : ∀ i, siteLoad a i ≤ siteLoad a p)
    (hk : k ≤ #(triangles a U) + e)
    (hw : 3 * q + 2 * (∑ i, excess a i) ≤ 2 * e)
    (hz : 10 * q + 5 * excess a p + 2 * (∑ i ∈ univ.erase p, excess a i) +
      Corners.narrow a p ≤ 6 * e + 3)
    (hg : 9 * Fintype.card ι + 6 * (∑ i, excess a i) ≤
      9 * #(triangles a U) + 3 * #(light a 1) + 6 * #(light a 2) + 15 * e) :
    CornerProfile k e q (siteLoad a p) (∑ i ∈ univ.erase p, excess a i) (Corners.narrow a p) := by
  let L := siteLoad a p
  let B := ∑ i ∈ univ.erase p, excess a i
  let D := ∑ i ∈ univ.erase p, excess a i ^ 2
  let C := ∑ i ∈ univ.erase p, #(supply a U i)
  have he : excess a p + B = ∑ i, excess a i := add_sum_erase _ _ (mem_univ _)
  have h₁ : D ≤ B ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => Nat.zero_le _
  have h₂ : D ≤ L * B := by
    unfold B
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq]
    exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (hp i))
  have h₃ : 3 * C ≤ D + 15 * e := by
    have hh := off_moment hu p
    change _ + 3 * C ≤ D + 6 * B + _ at hh
    omega
  have ht := charge hu ho
  rw [← add_sum_erase _ _ (mem_univ p)] at ht
  change 3 * _ ≤ _ + C at ht
  have hx : 3 * #(supply a U p) ≤ L ^ 2 := by
    have := supply_le a U p
    unfold L
    omega
  have hm : 9 * k ≤ L ^ 2 + D + 24 * e := by omega
  have hc := triangles_capacity hu
  rw [Fintype.card_fin] at hc
  have hr := triangle_cut hu ho p
  change 2 * _ ≤ _ + 2 * C at hr
  have hl : L ≤ excess a p + 3 := by unfold L excess; omega
  refine ⟨(card_le_univ _).trans_eq (Fintype.card_fin q), narrow_le a p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 3 * q + 2 * (L + B) ≤ _
    omega
  · change 10 * q + 5 * L + 2 * B + _ ≤ _
    omega
  · omega
  · exact hm.trans (by gcongr)
  · exact hm.trans (by gcongr)
  rw [mul_assoc 3]
  change 6 * k ≤ _ + 2 * B ^ 2 + _
  omega

end StabCode.Work
