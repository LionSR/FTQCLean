/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Majority
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Placing pairs of experiments on disjoint sets of locations

A local stochastic lower bound. Consider two coupled finite experiments,
each having a subprobability of mass `r` satisfying all the required
upper bounds. They may be placed uniformly on one of `N` disjoint copies
with total mass `min 1 (N r)`. A nonempty request can hit at most one copy.
An event which holds on at least one member of every pair therefore has
probability at least half this mass under a *single* local stochastic law.
-/

open Finset

namespace IsLocalStochastic.DisjointExperiments

variable {B X Y Ω : Type*} [Fintype B] [Fintype Ω] [DecidableEq X] [DecidableEq Y]
  [Fintype Y]

/-- Use copy `b` and draw `ω`. -/
def placed (label : B × X → Y) (A : Ω → Finset X) (z : B × Ω) : Finset Y :=
  (A z.2).image fun i => label (z.1, i)

omit [Fintype Y] in
private theorem restrict (label : B × X → Y) (inj : Function.Injective label)
    (A : Ω → Finset X) {S : Finset Y} (hne : S.Nonempty) {b : B} {ω : Ω}
    (hs : S ⊆ placed label A (b, ω)) :
    ∃ R : Finset X, R.image (fun i => label (b, i)) = S ∧
      (univ.filter fun z => S ⊆ placed label A z).card ≤
        (univ.filter fun x => R ⊆ A x).card := by
  let R := (A ω).filter fun i => label (b, i) ∈ S
  have eq : R.image (fun i => label (b, i)) = S := by
    ext j
    constructor
    · rintro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i, hi, he⟩ := mem_image.mp (hs h)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, he.symm ▸ h⟩, he⟩
  have nonempty : R.Nonempty := by
    rw [← eq] at hne
    exact image_nonempty.mp hne
  have key {z : B × Ω} (hz : S ⊆ placed label A z) : z.1 = b ∧ R ⊆ A z.2 := by
    have h (i) (hi : i ∈ R) : z.1 = b ∧ i ∈ A z.2 := by
      obtain ⟨k, hk, he⟩ := mem_image.mp (hz (mem_filter.mp hi).2)
      have e : (z.1, k) = (b, i) := inj he
      have hk' : k = i := congrArg Prod.snd e
      exact ⟨congrArg Prod.fst e, hk' ▸ hk⟩
    obtain ⟨i, hi⟩ := nonempty
    exact ⟨(h _ hi).1, fun j hj => (h j hj).2⟩
  refine ⟨R, eq, card_le_card_of_injOn Prod.snd (fun z hz =>
    mem_filter.mpr ⟨mem_univ _, (key (mem_filter.mp hz).2).2⟩) ?_⟩
  exact fun z hz y hy he => Prod.ext
    ((key (mem_filter.mp hz).2).1.trans (key (mem_filter.mp hy).2).1.symm) he

/-- Unused probability goes on the empty fault set. -/
noncomputable def law (α : ℝ) (Z : Ω → Finset Y) (S : Finset Y) : ℝ :=
  (if S = ∅ then 1 - α else 0) + fiberWeight Z (fun _ => α / Fintype.card Ω) S

private theorem law_sum {α : ℝ} (Z : Ω → Finset Y) (hΩ : 0 < Fintype.card Ω) :
    ∑ S, law α Z S = 1 := by
  have e : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  unfold law fiberWeight
  rw [sum_add_distrib, sum_ite_eq', sum_fiberwise, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ e]
  simp

theorem law_event {α : ℝ} (Z : Ω → Finset Y) (P : Finset Y → Prop)
    [DecidablePred P] :
    ∑ S with P S, law α Z S = (if P ∅ then 1 - α else 0) +
      ((univ.filter fun z => P (Z z)).card : ℝ) * (α / Fintype.card Ω) := by
  unfold law
  rw [sum_add_distrib, sum_ite_eq', sum_fiberWeight_filter, sum_const, nsmul_eq_mul]
  simp

theorem law_local {p : Y → ℝ} (hp : ∀ i, 0 ≤ p i)
    (label : B × X → Y) (inj : Function.Injective label)
    (A : Ω → Finset X) (h : 0 < Fintype.card (B × Ω)) {α r : ℝ}
    (ha : 0 ≤ α) (ha' : α ≤ 1) (har : α ≤ Fintype.card B * r)
    (count : ∀ b R, r * ((univ.filter fun x => R ⊆ A x).card : ℝ) ≤
      Fintype.card Ω * ∏ i ∈ R, p (label (b, i))) :
    IsLocalStochastic (law α (placed label A)) p where
  nonneg S := by
    unfold law fiberWeight
    refine add_nonneg (by split <;> linarith) (sum_nonneg fun _ _ => by positivity)
  sum_eq_one := law_sum _ h
  sum_superset_le S := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa using (law_sum (α := α) (placed label A) h).le
    rw [law_event, ite_eq_right (fun e => hS.ne_empty (subset_empty.mp e)), zero_add]
    rcases (univ.filter fun z => S ⊆ placed label A z).eq_empty_or_nonempty with he | ⟨⟨b, x⟩, hx⟩
    · rw [he, card_empty, Nat.cast_zero, zero_mul]
      exact prod_nonneg fun i _ => hp i
    obtain ⟨R, hR, c⟩ := restrict label inj A hS (mem_filter.mp hx).2
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ ((univ.filter fun x => R ⊆ A x).card : ℝ) * (Fintype.card B * r) :=
        mul_le_mul (Nat.cast_le.mpr c) har ha (by positivity)
      _ = Fintype.card B * (r * ((univ.filter fun x => R ⊆ A x).card : ℝ)) := by ring
      _ ≤ Fintype.card B * (Fintype.card Ω * ∏ i ∈ R, p (label (b, i))) :=
        mul_le_mul_of_nonneg_left (count b R) (by positivity)
      _ = _ := by
        rw [← hR, prod_image (fun i _ j _ e => congrArg Prod.snd (inj e)),
          Fintype.card_prod, Nat.cast_mul]
        ring

private theorem pair_lower (Z : Bool → Ω → Finset Y) (h : 0 < Fintype.card Ω)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (P : Finset Y → Prop) [DecidablePred P] (miss : ∀ ω, P (Z false ω) ∨ P (Z true ω)) :
    α / 2 ≤ ∑ S with P S, ∑ i, (1 / 2 : ℝ) * law α (Z i) S := by
  classical
  let F (i) := univ.filter fun z => P (Z i z)
  have sub : univ ⊆ F true ∪ F false := fun z _ => mem_union.mpr (by
    simpa only [F, mem_filter, mem_univ, true_and] using (miss z).symm)
  have c : (Fintype.card Ω : ℝ) ≤ (F true).card + ((F false).card : ℝ) := by
    have a := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ] at a
    exact_mod_cast a
  have d : α ≤ ((F true).card + ((F false).card : ℝ)) * (α / Fintype.card Ω) := by
    have e := mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ α / Fintype.card Ω)
    rwa [mul_div_cancel₀ _ (by positivity)] at e
  rw [sum_comm, Fintype.sum_bool, ← mul_sum, ← mul_sum, law_event, law_event]
  unfold F at d
  split <;> linarith

/-- **Amplification by disjoint placements.** The same distribution
works simultaneously for every event which hits at least one arm of
every coupled pair of experiments. -/
theorem exists_law {p : Y → ℝ} (hp : ∀ i, 0 ≤ p i)
    (label : B × X → Y) (inj : Function.Injective label)
    (A : Bool → Ω → Finset X) (h : 0 < Fintype.card (B × Ω)) {r : ℝ} (hr : 0 ≤ r)
    (count : ∀ i b R, r * ((univ.filter fun x => R ⊆ A i x).card : ℝ) ≤
      Fintype.card Ω * ∏ z ∈ R, p (label (b, z))) :
    ∃ w, IsLocalStochastic w p ∧ ∀ (P : Finset Y → Prop) [DecidablePred P],
      (∀ z, P (placed label (A false) z) ∨ P (placed label (A true) z)) →
      min 1 (Fintype.card B * r) / 2 ≤ ∑ S with P S, w S := by
  let α := min 1 (Fintype.card B * r)
  have ha : 0 ≤ α := le_min zero_le_one (by positivity)
  have ha' : α ≤ 1 := min_le_left _ _
  have hnoise := fun i => law_local hp label inj (A i) h ha ha' (min_le_right _ _) (count i)
  refine ⟨_, mixture (c := fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (by norm_num [Fintype.sum_bool]) hnoise, ?_⟩
  exact fun P _ miss => pair_lower (fun i => placed label (A i)) h ha ha' P miss

end IsLocalStochastic.DisjointExperiments
