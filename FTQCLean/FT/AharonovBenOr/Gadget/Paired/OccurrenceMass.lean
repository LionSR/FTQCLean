/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Finite Bernoulli recurrences on physical occurrence sets

A location is a single draw even if its fault acts on several ports.
The scalar recurrence is over distinct locations and works over the
rationals as well as the reals. It does not assume independent lanes.
-/

open scoped BigOperators

namespace FTQCLean.AharonovBenOr

namespace OccurrenceMass

variable {L A : Type*} [DecidableEq L] [CommRing A]

/-- Independent weight restricted to the supplied location set. -/
def weight (rate : L → A) (sites marked : Finset L) : A :=
  (∏ i ∈ marked, rate i) * ∏ i ∈ sites \ marked, (1 - rate i)

/-- Weighted expectation of an observable on the marked subset. -/
def expect (rate : L → A) (sites : Finset L) (f : Finset L → A) : A :=
  ∑ marked ∈ sites.powerset, weight rate sites marked * f marked

theorem expect_empty (rate : L → A) (f : Finset L → A) :
    expect rate ∅ f = f ∅ := by
  simp [expect, weight]

theorem weight_insert_unmarked (rate : L → A) {sites marked : Finset L} {i : L}
    (hi : i ∉ sites) (hm : marked ⊆ sites) :
    weight rate (insert i sites) marked = (1 - rate i) * weight rate sites marked := by
  have hni := fun h => hi (hm h)
  have hs : insert i sites \ marked = insert i (sites \ marked) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    grind
  have hn : i ∉ sites \ marked := fun h => hi (Finset.mem_sdiff.mp h).1
  rw [weight, hs, Finset.prod_insert hn, weight]
  ring

theorem weight_insert_marked (rate : L → A) {sites marked : Finset L} {i : L}
    (hi : i ∉ sites) (hm : marked ⊆ sites) :
    weight rate (insert i sites) (insert i marked) = rate i * weight rate sites marked := by
  have hni := fun h => hi (hm h)
  have hs : insert i sites \ insert i marked = sites \ marked := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    grind
  rw [weight, hs, Finset.prod_insert hni, weight]
  ring

/-- One Bernoulli step. The observable can retain a multicomponent
union state, an exact count, or any other deterministic statistic. -/
theorem expect_insert (rate : L → A) {sites : Finset L} {i : L} (hi : i ∉ sites)
    (f : Finset L → A) :
    expect rate (insert i sites) f =
      (1 - rate i) * expect rate sites f +
        rate i * expect rate sites (fun marked => f (insert i marked)) := by
  have hd : Disjoint sites.powerset (sites.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro s hs ht
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ht
    exact hi ((Finset.mem_powerset.mp hs) (Finset.mem_insert_self i t))
  have hinj : ∀ a ∈ sites.powerset, ∀ b ∈ sites.powerset, insert i a = insert i b → a = b := by
    intro a ha b hb hab
    have ha' : i ∉ a := fun h => hi (Finset.mem_powerset.mp ha h)
    have hb' : i ∉ b := fun h => hi (Finset.mem_powerset.mp hb h)
    calc
      a = (insert i a).erase i := (Finset.erase_insert ha').symm
      _ = (insert i b).erase i := congrArg (fun s : Finset L => s.erase i) hab
      _ = b := Finset.erase_insert hb'
  rw [expect, Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj]
  simp only [expect, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    rw [weight_insert_unmarked rate hi (Finset.mem_powerset.mp hs), mul_assoc]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [weight_insert_marked rate hi (Finset.mem_powerset.mp hs), mul_assoc]

/-- Empty and marked branches exhaust the physical uncertainty. -/
theorem expect_one (rate : L → A) (sites : Finset L) :
    expect rate sites (fun _ => 1) = 1 := by
  induction sites using Finset.induction_on with
  | empty => exact expect_empty rate _
  | insert i s hi ih => rw [expect_insert rate hi, ih]; ring

/-- Specialization to the complement-product law already used by the
local-stochastic API. -/
theorem weight_univ [Fintype L] (rate : L → ℝ) (marked : Finset L) :
    weight rate Finset.univ marked = faultWeight rate marked := by
  rfl

/-- Subset cumulative distribution of a union of arbitrary footprints.
A location is required to be unmarked exactly when its own footprint
is not contained in the upper mask. -/
theorem expect_union_subset {D : Type*} [DecidableEq D]
    (rate : L → A) (sites : Finset L) (footprint : L → Finset D) (bound : Finset D) :
    expect rate sites (fun s => if s.biUnion footprint ⊆ bound then 1 else 0) =
      ∏ i ∈ sites, if footprint i ⊆ bound then 1 else 1 - rate i := by
  induction sites using Finset.induction_on with
  | empty => simp [expect_empty]
  | insert i s hi ih =>
    rw [expect_insert rate hi, ih, Finset.prod_insert hi]
    by_cases h : footprint i ⊆ bound
    · simp only [Finset.biUnion_insert, Finset.union_subset_iff, h, true_and, ite_true, ih]
      ring
    · simp [Finset.biUnion_insert, Finset.union_subset_iff, h, expect]

/-- A ring homomorphism transports the exact computation, in particular
from rational rates to the real scalar used by physical probabilities. -/
theorem map_expect {B : Type*} [CommRing B] (φ : A →+* B)
    (rate : L → A) (sites : Finset L) (f : Finset L → A) :
    φ (expect rate sites f) = expect (fun i => φ (rate i)) sites (fun s => φ (f s)) := by
  simp [expect, weight, map_sum, map_prod]

end OccurrenceMass

end FTQCLean.AharonovBenOr
