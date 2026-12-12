/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Wilson's theorem for finite abelian groups

Let `G` be a finite commutative group and `T = {g : g² = 1}` its `2`-torsion.

* `prod_univ_eq_prod_T`: `∏_{g ∈ G} g = ∏_{g ∈ T} g` (pair `g` with `g⁻¹`);
* `prod_T_of_two_lt`: if `T` has more than two elements then `∏_{g ∈ T} g = 1` (the cosets of a
  Klein four-subgroup `{1, a, b, ab} ⊆ T` each multiply to `1`);
* `prod_univ`: **Miller's theorem** — `∏_{g ∈ G} g = 1` unless `G` has exactly one element of
  order `2`, in which case the product is that element;
* `prod_units_zmod`: **Gauss's generalization of Wilson's theorem** — for `n > 2`, the product of
  the units of `ℤ/n` is `-1` if `x² = 1` has exactly two solutions (`±1`) and `1` otherwise.

## References
* G. A. Miller, *A new proof of the generalized Wilson's theorem*, Ann. of Math. 4 (1903).
-/

open Finset

namespace GaussWilson

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The `2`-torsion of `G`. -/
def T (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] : Finset G :=
  univ.filter fun g => g * g = 1

theorem mem_T {g : G} : g ∈ T G ↔ g * g = 1 := by simp [T]

/-- Pairing `g` with `g⁻¹`: only the `2`-torsion survives. -/
theorem prod_univ_eq_prod_T : ∏ g : G, g = ∏ g ∈ T G, g := by
  rw [← prod_filter_mul_prod_filter_not univ (fun g : G => g * g = 1)]
  have h : ∏ g ∈ univ.filter (fun g : G => ¬ g * g = 1), g = 1 := by
    refine prod_involution (fun g _ => g⁻¹) (fun g _ => mul_inv_cancel g) ?_ ?_ ?_
    · intro g hg _ heq
      simp only [mem_filter, mem_univ, true_and] at hg
      apply hg
      calc g * g = g * g⁻¹ := by rw [heq]
        _ = 1 := mul_inv_cancel g
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      intro h'; apply hg
      calc g * g = (g⁻¹ * g⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
        _ = 1 := by rw [h', inv_one]
    · intro g _; exact inv_inv g
  rw [h, mul_one]; rfl

/-- In a group of exponent `2` with a Klein four-subgroup, the product of all elements is `1`. -/
theorem prod_T_of_two_lt (hT : 2 < #(T G)) : ∏ g ∈ T G, g = 1 := by
  -- pick `a ≠ 1` and `b ∉ {1, a}` in `T`
  obtain ⟨a, ha, ha1⟩ : ∃ a ∈ T G, a ≠ 1 := by
    by_contra h
    push Not at h
    have : T G ⊆ {1} := fun g hg => mem_singleton.mpr (h g hg)
    have := card_le_card this
    simp at this; omega
  obtain ⟨b, hb, hb1, hba⟩ : ∃ b ∈ T G, b ≠ 1 ∧ b ≠ a := by
    by_contra h
    push Not at h
    have : T G ⊆ {1, a} := fun g hg => by
      by_cases hg1 : g = 1
      · simp [hg1]
      · simp [h g hg hg1]
    have := (card_le_card this).trans (card_insert_le _ _)
    simp at this; omega
  rw [mem_T] at ha hb
  have hinvT : ∀ g ∈ T G, ∀ h ∈ T G, g * h ∈ T G := by
    intro g hg h hh
    rw [mem_T] at hg hh ⊢
    calc g * h * (g * h) = (g * g) * (h * h) := by rw [mul_mul_mul_comm]
      _ = 1 := by rw [hg, hh, one_mul]
  -- the four translates `g, ag, bg, abg` partition `T` into blocks with product `1`
  set K : Finset G := {1, a, b, a * b}
  have hK4 : ∀ g ∈ T G, ∏ k ∈ K, g * k = 1 := by
    intro g hg
    rw [mem_T] at hg
    have hab1 : a * b ≠ 1 := by
      intro h; apply hba
      calc b = a * a * b := by rw [ha, one_mul]
        _ = a * (a * b) := by rw [mul_assoc]
        _ = a := by rw [h, mul_one]
    have haba : a * b ≠ a := fun h => hb1 (by
      calc b = a⁻¹ * (a * b) := by rw [inv_mul_cancel_left]
        _ = 1 := by rw [h, inv_mul_cancel])
    have habb : a * b ≠ b := fun h => ha1 (by
      calc a = a * b * b⁻¹ := by rw [mul_inv_cancel_right]
        _ = 1 := by rw [h, mul_inv_cancel])
    simp only [K]
    rw [prod_insert (by simp [Ne.symm ha1, Ne.symm hb1, Ne.symm hab1]),
      prod_insert (by simp [Ne.symm hba, Ne.symm haba]), prod_insert (by simp [Ne.symm habb]),
      prod_singleton]
    calc g * 1 * (g * a * (g * b * (g * (a * b)))) = (g * g) * (g * g) * (a * a) * (b * b) := by
          simp only [mul_one]; ac_rfl
      _ = 1 := by rw [hg, ha, hb, one_mul, one_mul, one_mul]
  -- fiber decomposition along the quotient by `K`
  have hKT : K ⊆ T G := by
    intro k hk
    simp only [K, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · simp [mem_T]
    · exact mem_T.mpr ha
    · exact mem_T.mpr hb
    · exact hinvT _ (mem_T.mpr ha) _ (mem_T.mpr hb)
  have hKmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K := by
    intro k hk k' hk'
    simp only [K, mem_insert, mem_singleton] at hk hk' ⊢
    rcases hk with rfl | rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl | rfl <;>
      simp [mul_comm, mul_left_comm, ha, hb]
  have hKinv : ∀ k ∈ K, k⁻¹ ∈ K := by
    intro k hk
    have : k * k = 1 := mem_T.mp (hKT hk)
    rwa [inv_eq_of_mul_eq_one_right this]
  let R : Setoid G :=
    { r := fun y x => y * x⁻¹ ∈ K
      iseqv :=
        { refl := fun x => by simp [K]
          symm := fun {y x} h => by
            have := hKinv _ h
            rwa [mul_inv_rev, inv_inv] at this
          trans := fun {y x z} h h' => by
            have := hKmul _ h _ h'
            rwa [mul_assoc, inv_mul_cancel_left] at this } }
  classical
  refine prod_cancels_of_partition_cancels R fun x hx => ?_
  have hfib : (T G).filter (fun y => R y x) = K.image (x * ·) := by
    ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨-, hy⟩
      exact ⟨y * x⁻¹, hy, by rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨hinvT _ hx _ (hKT hk), ?_⟩
      change x * k * x⁻¹ ∈ K
      rwa [mul_comm, inv_mul_cancel_left]
  rw [hfib, prod_image (fun _ _ _ _ h => mul_left_cancel h)]
  exact hK4 x hx

theorem one_mem_T : (1 : G) ∈ T G := mem_T.mpr (one_mul 1)

/-- **Miller's theorem**, generic case: unless `G` has exactly one involution, the product of all
its elements is `1`. -/
theorem prod_univ_of_card_ne_two (h : #(T G) ≠ 2) : ∏ g : G, g = 1 := by
  rw [prod_univ_eq_prod_T]
  rcases Nat.lt_or_ge 2 #(T G) with h3 | h3
  · exact prod_T_of_two_lt h3
  have h1 : #(T G) = 1 := by
    have := card_pos.mpr ⟨_, one_mem_T (G := G)⟩
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  have h1x : (1 : G) ∈ ({x} : Finset G) := hx ▸ one_mem_T
  have : x = 1 := (mem_singleton.mp h1x).symm
  rw [hx, prod_singleton, this]

/-- **Miller's theorem**, exceptional case: if `t` is the unique involution of `G`, the product of
all elements of `G` is `t`. -/
theorem prod_univ_of_card_eq_two (h : #(T G) = 2) {t : G} (ht : t * t = 1) (ht1 : t ≠ 1) :
    ∏ g : G, g = t := by
  rw [prod_univ_eq_prod_T]
  have hsub : ({1, t} : Finset G) ⊆ T G := by
    intro g hg
    simp only [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact one_mem_T
    · exact mem_T.mpr ht
  have heq : ({1, t} : Finset G) = T G :=
    eq_of_subset_of_card_le hsub (by rw [h, card_pair (Ne.symm ht1)])
  rw [← heq, prod_pair (Ne.symm ht1), one_mul]

/-- **Gauss's generalization of Wilson's theorem**: for `n > 2`, if `x² = 1` has exactly two
solutions in `(ℤ/n)ˣ`, the product of all units is `-1`. -/
theorem prod_units_zmod_of_card_eq_two {n : ℕ} [NeZero n] (hn : 2 < n) (h : #(T (ZMod n)ˣ) = 2) :
    ∏ u : (ZMod n)ˣ, u = -1 := by
  have : Fact (2 < n) := ⟨hn⟩
  refine prod_univ_of_card_eq_two h (t := -1) (by simp) ?_
  intro h1
  apply ZMod.neg_one_ne_one (n := n)
  have := congrArg Units.val h1
  simpa using this

/-- **Gauss's generalization of Wilson's theorem**, other case: if `x² = 1` does not have exactly
two solutions in `(ℤ/n)ˣ`, the product of all units is `1`. -/
theorem prod_units_zmod_of_card_ne_two {n : ℕ} [NeZero n] (h : #(T (ZMod n)ˣ) ≠ 2) :
    ∏ u : (ZMod n)ˣ, u = 1 :=
  prod_univ_of_card_ne_two h

end GaussWilson
