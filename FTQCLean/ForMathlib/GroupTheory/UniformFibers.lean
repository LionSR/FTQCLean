/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform fibers and cancellation for finite additive maps

Even when a homomorphism is not onto, a multiple of the order of
its codomain dividing the domain forces the corresponding multiple
in every fiber. In particular this can make a sum vanish regardless
of the values of the summand.
-/

open Finset Function

namespace AddMonoidHom

variable {G H M : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
  {f : G →+ H} {m : ℕ}

theorem dvd_ker_of_mul_dvd (f : G →+ H) (h : m * Fintype.card H ∣ Fintype.card G) :
    m ∣ Nat.card f.ker := by
  have hh : m * Nat.card H ∣ Nat.card G := by simpa only [Nat.card_eq_fintype_card] using h
  have hd : m * Nat.card f.range ∣ Nat.card G :=
    (Nat.mul_dvd_mul_left m (AddSubgroup.card_addSubgroup_dvd_card f.range)).trans hh
  rw [← AddSubgroup.card_ker_mul_card_range f] at hd
  exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos hd

variable [DecidableEq H]

omit [Fintype H] in
theorem card_fiber_of_mem (f : G →+ H) (y : H) (hy : y ∈ f.range) :
    #(univ.filter fun x => f x = y) = Nat.card f.ker := by
  classical
  obtain ⟨a, rfl⟩ := mem_range.mp hy
  have he : #(univ.filter fun x => f x = 0) = Nat.card f.ker := by
    change _ = Nat.card {x // f x = 0}
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x => f x = 0)).symm
  rw [← he]
  refine card_bij (fun x _ => x - a) ?_ (fun _ _ _ _ h => sub_left_inj.mp h) ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (map_sub _ _ _).trans (sub_eq_zero.mpr (mem_filter.mp hx).2)⟩
  intro x hx
  exact ⟨x + a, mem_filter.mpr ⟨mem_univ _, by rw [map_add, (mem_filter.mp hx).2, zero_add]⟩,
    add_sub_cancel_right _ _⟩

theorem fiber_mul_card_of_surjective (hf : Surjective f) (y : H) :
    #(univ.filter fun x => f x = y) * Fintype.card H = Fintype.card G := by
  rw [f.card_fiber_of_mem y (mem_range.mpr (hf y))]
  simpa only [Nat.card_eq_fintype_card (α := H), Nat.card_eq_fintype_card (α := G)] using
    AddSubgroup.card_ker_mul_card_of_surjective hf

omit [DecidableEq H] in
/-- A cancellation test requiring no rank or image computation. -/
theorem sum_comp_eq_zero_of_dvd [AddCommMonoid M] (f : G →+ H)
    (h : m * Fintype.card H ∣ Fintype.card G) (g : H → M) (hg : ∀ y, m • g y = 0) :
    ∑ x, g (f x) = 0 := by
  classical
  rw [← sum_fiberwise univ f (fun x => g (f x))]
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : y ∈ f.range
  · have hh : ∑ x with f x = y, g (f x) = ∑ _x with f _x = y, g y :=
      sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2
    obtain ⟨a, ha⟩ := f.dvd_ker_of_mul_dvd h
    rw [hh, sum_const, f.card_fiber_of_mem y hy, ha, Nat.mul_comm, mul_smul, hg, smul_zero]
  have hh : univ.filter (fun x => f x = y) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ hx => hy (mem_range.mpr ⟨x, hx⟩)
  rw [hh, sum_empty]

end AddMonoidHom
