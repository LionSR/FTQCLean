/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Averaging over maximally separated pairs of subsets

In a layer of the Boolean cube, pair each set with all other sets
of the same size having as large a union as possible. Both marginals
are uniform. This permits transferring a bound on each such pair to
a bound on the whole layer and then to the cube.
-/

open Finset

namespace DisjointShell

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

/-- The layer of all sets of size `t`. -/
def layer (ι : Type*) [Fintype ι] (t : ℕ) := (univ : Finset ι).powersetCard t

omit [DecidableEq ι] in
@[simp] theorem mem_layer {A : Finset ι} : A ∈ layer ι t ↔ A.card = t := by
  simp [layer,mem_powersetCard]

private theorem regular {A : Finset ι} (ha : A ∈ layer ι t) :
    #{B ∈ layer ι t | Disjoint A B} = (Fintype.card ι - t).choose t := by
  have h : (layer ι t).filter (Disjoint A) = Aᶜ.powersetCard t := by
    ext B
    simp only [mem_filter,mem_layer,mem_powersetCard]
    rw [and_comm]
    exact and_congr_left' (by
      rw [disjoint_comm,Finset.disjoint_left]
      simp [Finset.subset_iff])
  rw [h,card_powersetCard,card_compl,mem_layer.mp ha]

omit [DecidableEq ι] in
theorem disjoint (f : Finset ι → ℝ) (ht : 2 * t ≤ Fintype.card ι)
    (h : ∀ A B : Finset ι, A.card = t → B.card = t → Disjoint A B → 0 ≤ f A + f B) :
    0 ≤ ∑ A ∈ layer ι t, f A := by
  classical
  let S := layer ι t
  let d := (Fintype.card ι - t).choose t
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₁ : ∑ A ∈ S, ∑ B ∈ S with Disjoint A B, f A = d * ∑ A ∈ S, f A := by
    rw [mul_sum]
    refine sum_congr rfl fun A ha => ?_
    rw [sum_const,nsmul_eq_mul,regular ha]
  have h₂ : ∑ A ∈ S, ∑ B ∈ S with Disjoint A B, f B = d * ∑ A ∈ S, f A := by
    refine Eq.trans ?_ h₁
    simp_rw [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by simp [disjoint_comm]
  have h₃ : 0 ≤ ∑ A ∈ S, ∑ B ∈ S with Disjoint A B, (f A + f B) := by
    exact sum_nonneg fun A ha => sum_nonneg fun B hb =>
      h A B (mem_layer.mp ha) (mem_layer.mp (mem_filter.mp hb).1) (mem_filter.mp hb).2
  simp_rw [sum_add_distrib,h₁,h₂] at h₃
  exact nonneg_of_mul_nonneg_right (by linarith only [h₃] : 0 ≤ ↑d * ∑ A ∈ S, f A) hd

private theorem flip (f : Finset ι → ℝ) (ht : t ≤ Fintype.card ι) :
    ∑ A ∈ layer ι (Fintype.card ι - t), f Aᶜ = ∑ A ∈ layer ι t, f A := by
  refine sum_bij' (fun A _ => Aᶜ) (fun A _ => Aᶜ) ?_ ?_
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) (fun _ _ => rfl)
  · intro A hA
    rw [mem_layer,card_compl,mem_layer.mp hA]
    omega
  · intro A hA
    rw [mem_layer,card_compl,mem_layer.mp hA]

theorem separated (f : Finset ι → ℝ) (ht : t ≤ Fintype.card ι)
    (h : ∀ A B : Finset ι, A.card = t → B.card = t →
      (A ∪ B).card = min (2 * t) (Fintype.card ι) → 0 ≤ f A + f B) :
    0 ≤ ∑ A ∈ layer ι t, f A := by
  rcases le_total (2*t) (Fintype.card ι) with ha | ha
  · refine disjoint f ha fun A B hA hB hd => h A B hA hB ?_
    rw [card_union_of_disjoint hd,hA,hB,min_eq_left ha,two_mul]
  rw [← flip f ht]
  refine disjoint (fun A => f Aᶜ) (by omega) fun A B hA hB hd => ?_
  refine h _ _ (by rw [card_compl,hA]; omega) (by rw [card_compl,hB]; omega) ?_
  have h₀ : Aᶜ ∪ Bᶜ = univ := by
    ext i
    simp only [mem_union,mem_compl,mem_univ,iff_true]
    exact or_iff_not_imp_left.mpr fun hi => Finset.disjoint_left.mp hd (not_not.mp hi)
  rw [h₀,card_univ,min_eq_right ha]

/-- A paired inequality at every size transfers to the whole cube. -/
theorem total (f : Finset ι → ℝ)
    (h : ∀ A B : Finset ι, A.card = B.card →
      (A ∪ B).card = min (2 * A.card) (Fintype.card ι) → 0 ≤ f A + f B) :
    0 ≤ ∑ A, f A := by
  have hm : ∀ A ∈ (univ : Finset (Finset ι)), A.card ∈ range (Fintype.card ι + 1) :=
    fun A _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ A))
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_nonneg fun t ht => ?_
  have eq : univ.filter (fun A : Finset ι => A.card = t) = layer ι t := by ext; simp
  rw [eq]
  refine separated f (Nat.le_of_lt_succ (mem_range.mp ht)) fun A B hA hB hU =>
    h A B (hA.trans hB.symm) (by rwa [hA])

end DisjointShell
