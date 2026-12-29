/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Finset.NoncommProd

/-!
# Order bounds for products of compatible positive operators

Families indexed by distinct sites commute with one another. The two
factors at the same site need not commute. This allows multiplication
of the individual Loewner bounds.
-/

open Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] {S : Finset ι}
    {f g : ι → Matrix n n ℂ}

theorem noncommProd_nonneg (h : (S : Set ι).Pairwise (Function.onFun Commute f))
    (hp : ∀ i ∈ S, 0 ≤ f i) : 0 ≤ S.noncommProd f h := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [noncommProd_empty]; exact zero_le_one
  | insert i S hi ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ hi]
    refine (noncommProd_commute S f _ (f i) ?_).mul_nonneg (hp i (mem_insert_self _ _))
      (ih _ fun j hj => hp j (mem_insert_of_mem hj))
    exact fun j hj => h (mem_insert_self i S) (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)

/-- Multiply pointwise bounds if factors at different indices commute,
even across the two families. -/
theorem noncommProd_le_noncommProd
    (hf : (S : Set ι).Pairwise (Function.onFun Commute f))
    (hg : (S : Set ι).Pairwise (Function.onFun Commute g))
    (hfg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Commute (f i) (g j))
    (h₀ : ∀ i ∈ S, 0 ≤ f i) (hle : ∀ i ∈ S, f i ≤ g i) :
    S.noncommProd f hf ≤ S.noncommProd g hg := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [noncommProd_empty, noncommProd_empty]
  | insert i S hi ih =>
    have hs : S ⊆ insert i S := subset_insert _ _
    have hii := mem_insert_self i S
    have hn (j : ι) (hj : j ∈ S) : i ≠ j := by rintro rfl; exact hi hj
    have hf' := hf.mono (coe_subset.2 hs)
    have hg' := hg.mono (coe_subset.2 hs)
    have hle' := ih hf' hg' (fun k hk j hj => hfg k (hs hk) j (hs hj))
      (fun k hk => h₀ k (hs hk)) (fun k hk => hle k (hs hk))
    have hgp := noncommProd_nonneg hg' fun k hk => (h₀ k (hs hk)).trans (hle k (hs hk))
    have h₁ := noncommProd_commute S f hf' (f i) fun j hj => hf hii (hs hj) (hn j hj)
    have h₂ := noncommProd_commute S g hg' (f i) fun j hj => hfg i hii j (hs hj) (hn j hj)
    have h₃ := noncommProd_commute S g hg' (g i) fun j hj => hg hii (hs hj) (hn j hj)
    rw [noncommProd_insert_of_notMem _ _ _ _ hi, noncommProd_insert_of_notMem _ _ _ _ hi]
    calc
      _ ≤ f i * S.noncommProd g hg' := by
        rw [← sub_nonneg, ← Matrix.mul_sub]
        exact (h₂.sub_right h₁).mul_nonneg (h₀ i hii) (sub_nonneg.2 hle')
      _ ≤ _ := by
        rw [← sub_nonneg, ← Matrix.sub_mul]
        exact (h₃.sub_left h₂).mul_nonneg (sub_nonneg.2 (hle i hii)) hgp

end Matrix
