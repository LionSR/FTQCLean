/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.ComplementPairs
import FTQCLean.FT.Noise.Models.IndependentGroups

/-!
# Independent repetition blocks obtained from groups of locations

A block consists of groups indexed by `I`. A group is marked if any of
its locations faults. The groups across all blocks are disjoint and
have the same mark probability `q`. Two finite bounds are useful for
leakage. A decoder which fails on one of every complementary pair
pays the exact overlap from `ComplementPairs`. If the decoder learns
all marks, we can still compute the probability of a full block.
-/

open Finset IsLocalStochastic

namespace IndependentAmbiguity

variable {B I X : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X]

/-- Group a subset of the product by its first coordinate. -/
def splitBlocks : Finset (B × I) ≃ (B → Finset I) where
  toFun S b := univ.filter fun i => (b, i) ∈ S
  invFun x := univ.filter fun p => p.2 ∈ x p.1
  left_inv S := by ext; simp
  right_inv x := by ext; simp

/-- The set of marked groups in each block. -/
def sample (G : B × I → Finset X) (S : Finset X) : B → Finset I :=
  splitBlocks (hitBlocks G S)

omit [Fintype X] in
theorem mem_sample {G : B × I → Finset X} {S : Finset X} {b : B} {i : I} :
    i ∈ sample G S b ↔ ∃ a ∈ G (b, i), a ∈ S := by
  simp [sample, splitBlocks, mem_hitBlocks, not_disjoint_iff]

variable (p : X → ℝ) (G : B × I → Finset X)
  (hd : Pairwise fun a b => Disjoint (G a) (G b)) (q : ℝ)
  (hr : ∀ i, 1 - ∏ a ∈ G i, (1 - p a) = q)

include hd hr in
theorem mean_sample (f : (B → Finset I) → ℝ) :
    ∑ S, f (sample G S) * faultWeight p S =
      ∑ x : B → Finset I, productWeight (fun _ => faultWeight (fun _ => q)) x * f x := by
  unfold sample
  rw [← sum_mul_fiberWeight (hitBlocks G) (faultWeight p) (fun U => f (splitBlocks U)),
    hitBlocks_law p G hd, funext hr]
  refine Fintype.sum_equiv splitBlocks _ _ fun U => ?_
  rw [mul_comm]
  congr 1
  simp [productWeight, faultWeight_eq_prod, Fintype.prod_prod_type, splitBlocks]

include hd hr in
/-- **Independent block obstruction.** Any predicate which holds on
one of every complementary pair has at least this probability. -/
theorem opposed_sample (hq : 0 ≤ q) (hq' : q ≤ 1)
    (P : (B → Finset I) → Prop) [DecidablePred P]
    (opp : ∀ b x, P x ∨ P (Function.update x b (x b)ᶜ)) :
    (1 - (1 - repetition (Fintype.card I) q) ^ Fintype.card B) / 2 ≤
      ∑ S with P (sample G S), faultWeight p S := by
  let f (x : B → Finset I) : ℝ := if P x then -1 else 1
  have upper (x) : f x ≤ 1 := by unfold f; split <;> norm_num
  have pair (b) (x) : f x + f (Function.update x b (x b)ᶜ) ≤ 0 := by
    rcases opp b x with h | h <;> unfold f <;> rw [ite_eq_left h] <;> split <;> norm_num
  have h := overlap_bound (faultWeight_nonneg (p := fun _ : I => q) (fun _ => hq)
    (fun _ => hq')) (sum_faultWeight _) (g := compl) compl_involutive upper pair
  rw [overlap_faultWeight, ← mean_sample p G hd q hr f] at h
  have eq (S) : f (sample G S) * faultWeight p S =
      faultWeight p S - 2 * (if P (sample G S) then faultWeight p S else 0) := by
    unfold f
    split <;> ring
  simp_rw [eq] at h
  rw [sum_sub_distrib, sum_faultWeight, ← mul_sum, ← sum_filter] at h
  linarith

include hd hr in
/-- Probability that at least one entire block is marked. -/
theorem full_sample :
    ∑ S with (∃ b, sample G S b = univ), faultWeight p S =
      1 - (1 - q ^ Fintype.card I) ^ Fintype.card B := by
  let f (x : B → Finset I) : ℝ := ∏ b, if x b = univ then 0 else 1
  let w (U : Finset I) := faultWeight (fun _ => q) U
  let v (U : Finset I) := if U = univ then 0 else w U
  have hv : ∑ U, v U = 1 - q ^ Fintype.card I := by
    have e (U) : v U = w U - (if U = univ then w U else 0) := by
      unfold v
      split <;> simp
    simp_rw [e]
    rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    unfold w
    rw [sum_faultWeight]
    simp [faultWeight_eq_pow]
  have e (x : B → Finset I) : productWeight (fun _ => w) x * f x = ∏ b, v (x b) := by
    unfold productWeight f
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun b _ => by simp [v, mul_ite]
  have h := mean_sample p G hd q hr f
  change _ = ∑ x : B → Finset I, productWeight (fun _ => w) x * f x at h
  simp_rw [e] at h
  rw [← Fintype.prod_sum, prod_const, card_univ, hv] at h
  have eq (S) : f (sample G S) * faultWeight p S =
      faultWeight p S - (if ∃ b, sample G S b = univ then faultWeight p S else 0) := by
    split
    · next he =>
      obtain ⟨b, hb⟩ := he
      have hf : f (sample G S) = 0 := prod_eq_zero (mem_univ b) (by rw [ite_eq_left hb])
      simp [hf]
    · next he =>
      push Not at he
      simp [f, he]
  simp_rw [eq] at h
  rw [sum_sub_distrib, sum_faultWeight, ← sum_filter] at h
  linarith

end IndependentAmbiguity
