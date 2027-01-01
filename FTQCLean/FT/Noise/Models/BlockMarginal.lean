/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.FaultWeightMarginal
import Mathlib.Data.Fintype.BigOperators

/-!
# Product marginals of disjoint trigger blocks

The trigger array can be regrouped by assigning each trigger to one
independent copy. Conversely, a rectangular family of disjoint blocks
embedded in a larger array has the product law of its row marginals.
Unused triggers are unrestricted.
-/

open Finset

section Flags

variable {γ β : Type*} [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]

private def flagRows : Finset (γ × β) ≃ (γ → Finset β) where
  toFun z i := univ.filter fun j => (i, j) ∈ z
  invFun x := univ.filter fun a => a.2 ∈ x a.1
  left_inv z := by ext ⟨i, j⟩; simp
  right_inv x := by ext i j; simp

/-- Select each flag from the independent copy indexed by its group.
The selected flags have the original product law. -/
theorem sum_faultWeight_groups (p : β → ℝ) (group : β → γ) (f : Finset β → ℝ) :
    ∑ x : γ → Finset β, (∏ i, faultWeight p (x i)) *
        f (univ.filter fun j => j ∈ x (group j)) =
      ∑ T, faultWeight p T * f T := by
  let e : β ↪ γ × β := ⟨fun j => (group j, j), fun _ _ h => congrArg Prod.snd h⟩
  let q (a : γ × β) := p a.2
  refine Eq.trans ?_ (sum_faultWeight_comp e q f)
  rw [← Equiv.sum_comp flagRows]
  refine sum_congr rfl fun z _ => ?_
  have he (j) : e j = (group j, j) := rfl
  simp [faultWeight_eq_prod, Fintype.prod_prod_type, flagRows, q, he]

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq γ] in
/-- **Exact block factorization.** Row observables may have arbitrary signs. -/
theorem sum_faultWeight_blocks (e : γ × β ↪ α) (p : α → ℝ) (g : γ → Finset β → ℝ) :
    ∑ A, faultWeight p A * ∏ i, g i (univ.filter fun j => e (i, j) ∈ A) =
      ∏ i, ∑ B, faultWeight (fun j => p (e (i, j))) B * g i B := by
  classical
  let f (Z : Finset (γ × β)) := ∏ i, g i (flagRows Z i)
  refine Eq.trans ?_ ((sum_faultWeight_comp e p f).trans ?_)
  · simp [f, flagRows]
  rw [Fintype.prod_sum, ← Equiv.sum_comp flagRows]
  refine sum_congr rfl fun Z _ => ?_
  simp [f, faultWeight_eq_prod, Fintype.prod_prod_type, flagRows, prod_mul_distrib]

/-- A possibly different Boolean test per block. The probability of all
the requested tests passing is the product of the individual probabilities. -/
theorem sum_faultWeight_block_events (e : γ × β ↪ α) (p : α → ℝ)
    (P : γ → Finset β → Prop) [∀ i, DecidablePred (P i)] (T : Finset γ) :
    ∑ A with ∀ i ∈ T, P i (univ.filter fun j => e (i, j) ∈ A), faultWeight p A =
      ∏ i ∈ T, ∑ B with P i B, faultWeight (fun j => p (e (i, j))) B := by
  classical
  let g (i : γ) (B : Finset β) : ℝ := if i ∈ T → P i B then 1 else 0
  refine Eq.trans ?_ ((sum_faultWeight_blocks e p g).trans ?_)
  · rw [sum_filter]
    refine sum_congr rfl fun A _ => ?_
    simp only [g, Fintype.prod_boole, mul_ite, mul_one, mul_zero]
  rw [← prod_subset (subset_univ T) (f := fun i =>
    ∑ B, faultWeight (fun j => p (e (i, j))) B * g i B) (fun i _ hi => ?_)]
  · refine prod_congr rfl fun i hi => ?_
    simp [g, hi, sum_filter, mul_ite]
  simp [g, hi, sum_faultWeight]

end Flags
