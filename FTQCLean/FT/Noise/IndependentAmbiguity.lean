/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Exclusive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Independent opportunities for an undetectable logical flip

A score is at most one. In each of several disjoint blocks of
coordinates, there are pairs of events that give opposite answers.
Conditionally on all other coordinates, the scores on opposite events
sum to at most zero. For a product law this contracts the expected
score by a factor at most `1 - 2β` per pair of mass at least `β`
in a block, with the reductions adding within a block and the factors
multiplying across blocks. This is a new finite decision bound.
-/

open Finset

namespace IndependentAmbiguity

section OneBlock

variable {Ω A : Type*} [Fintype Ω] [Fintype A] {w f : Ω → ℝ} {M β : ℝ}

/-- Disjoint alternatives within one block. The distribution on each
alternative can be arbitrary. -/
structure Pairs (w : Ω → ℝ) (B : A × Bool → Finset Ω) (β : ℝ) : Prop where
  disjoint : ∀ a b, a ≠ b → Disjoint (B a) (B b)
  mass : ∀ a, β ≤ ∑ x ∈ B a, w x

variable {B : A × Bool → Finset Ω}

private theorem Pairs.sum_le (h : Pairs w B β) {v : Ω → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∑ a, ∑ x ∈ B a, v x ≤ ∑ x, v x := by
  classical
  have hd : (↑(univ : Finset (A × Bool)) : Set (A × Bool)).PairwiseDisjoint B :=
    fun a _ b _ e => h.disjoint a b e
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hv x)

theorem Pairs.nonneg (h : Pairs w B β) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) :
    0 ≤ 1 - 2 * Fintype.card A * β := by
  have hs := (sum_le_sum (s := univ) fun a _ => h.mass a).trans (h.sum_le hw)
  rw [hw1,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_bool] at hs
  push_cast at hs
  linarith

omit [Fintype Ω] in
private theorem loss_bound (hw : ∀ x, 0 ≤ w x) (hM : ∀ x, f x ≤ M)
    (hβ : 0 < β) {S : Finset Ω} (hm : β ≤ ∑ x ∈ S, w x) :
    ∃ y ∈ S, β * (M - f y) ≤ ∑ x ∈ S, w x * (M - f x) := by
  have hn : S.Nonempty := by
    by_contra! e
    simp [e] at hm
    linarith
  obtain ⟨y,hy,hmax⟩ := exists_max_image S f hn
  refine ⟨y,hy,(mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (hM y))).trans ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (sub_le_sub_left (hmax x hx) M) (hw x)

/-- One block of alternatives. The score only needs a one-sided
bound, so an invalid decoder may fail on both alternatives. -/
theorem Pairs.contract (h : Pairs w B β) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hβ : 0 ≤ β) (hM : ∀ x, f x ≤ M)
    (hopp : ∀ a, ∀ x ∈ B (a, false), ∀ y ∈ B (a, true), f x + f y ≤ 0) :
    ∑ x, w x * f x ≤ (1 - 2 * Fintype.card A * β) * M := by
  have lose (a : A) : 2 * β * M ≤ ∑ b : Bool, ∑ x ∈ B (a, b), w x * (M - f x) := by
    rcases hβ.eq_or_lt with e | pos
    · rw [← e,mul_zero,zero_mul]
      exact sum_nonneg fun _ _ => sum_nonneg fun x _ =>
        mul_nonneg (hw _) (sub_nonneg.mpr (hM x))
    obtain ⟨x,hx,hf⟩ := loss_bound hw hM pos (h.mass (a, false))
    obtain ⟨y,hy,ht⟩ := loss_bound hw hM pos (h.mass (a, true))
    rw [Fintype.sum_bool]
    linarith [mul_nonpos_of_nonneg_of_nonpos hβ (hopp a x hx y hy)]
  have hs := h.sum_le (v := fun x => w x * (M - f x))
    fun x => mul_nonneg (hw _) (sub_nonneg.mpr (hM x))
  rw [Fintype.sum_prod_type] at hs
  have ht := (sum_le_sum (s := univ) fun a _ => lose a).trans hs
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hw1,one_mul] at ht
  linarith

end OneBlock

section Product

variable {I X R A : Type*} [DecidableEq I] [Fintype I] [Fintype X]

/-- Product of the distributions at all sites. -/
def weight (w : I → X → ℝ) (x : I → X) : ℝ := ∏ i, w i (x i)

variable {w : I → X → ℝ}

omit [DecidableEq I] [Fintype X] in
theorem weight_nonneg (hw : ∀ i x, 0 ≤ w i x) (x : I → X) : 0 ≤ weight w x :=
  prod_nonneg fun i _ => hw i _

theorem sum_weight (h1 : ∀ i, ∑ x, w i x = 1) : ∑ x, weight w x = 1 := by
  simp only [weight,← Fintype.prod_sum,h1,prod_const_one]

/-- Replace the coordinates in the chosen block. -/
def replace (S : Finset I) (x y : I → X) (i : I) : X := if i ∈ S then y i else x i

omit [Fintype I] [Fintype X] in
theorem replace_comm {S T : Finset I} (hd : Disjoint S T) (x y z : I → X) :
    replace S (replace T x y) z = replace T (replace S x z) y := by
  funext i
  unfold replace
  split_ifs with hi hj
  · exact (disjoint_left.mp hd hi hj).elim
  all_goals rfl

/-- Average a score over a fresh sample on a single block. -/
def average (w : I → X → ℝ) (S : Finset I) (f : (I → X) → ℝ) (x : I → X) :=
  ∑ y, weight w y * f (replace S x y)

omit [Fintype I] [Fintype X] in
private def exchange (S : Finset I) : ((I → X) × (I → X)) ≃ ((I → X) × (I → X)) where
  toFun z := (replace S z.1 z.2, replace S z.2 z.1)
  invFun z := (replace S z.1 z.2, replace S z.2 z.1)
  left_inv z := by ext i <;> by_cases e : i ∈ S <;> simp [replace,e]
  right_inv z := by ext i <;> by_cases e : i ∈ S <;> simp [replace,e]

/-- Resampling a block preserves the mean under the product law. -/
theorem mean_average (h1 : ∀ i, ∑ x, w i x = 1) (S : Finset I) (f : (I → X) → ℝ) :
    ∑ x, weight w x * average w S f x = ∑ x, weight w x * f x := by
  have aux (x y : I → X) :
      weight w x * weight w y = weight w (replace S x y) * weight w (replace S y x) := by
    unfold weight
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases e : i ∈ S <;> simp [replace,e,mul_comm]
  let g := fun z : (I → X) × (I → X) => weight w z.1 * weight w z.2 * f z.1
  calc
    _ = ∑ z, g (exchange S z) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      rw [average,mul_sum]
      exact sum_congr rfl fun y _ => by rw [← mul_assoc,aux]; rfl
    _ = ∑ z, g z := Equiv.sum_comp (exchange S) g
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [g, ← sum_mul, ← mul_sum, sum_weight h1, mul_one]

/-- Holding all other coordinates fixed, opposite events in this
block have incompatible scores. -/
def Opposed (S : Finset I) (B : A × Bool → Finset (I → X)) (f : (I → X) → ℝ) : Prop :=
  ∀ z a, ∀ x ∈ B (a, false), ∀ y ∈ B (a, true),
    f (replace S z x) + f (replace S z y) ≤ 0

theorem Opposed.average {S T : Finset I} {B : A × Bool → Finset (I → X)}
    {f : (I → X) → ℝ} (hop : Opposed S B f) (hw : ∀ i x, 0 ≤ w i x) (hd : Disjoint S T) :
    Opposed S B (average w T f) := by
  intro z a x hx y hy
  unfold IndependentAmbiguity.average
  rw [← sum_add_distrib]
  exact sum_nonpos fun u _ => by
    rw [← mul_add, replace_comm hd.symm, replace_comm hd.symm z y]
    exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg hw _) (hop _ _ _ hx _ hy)

variable [Fintype A]

/-- **Product bound for disjoint ambiguous blocks.** The score may use
the full joint observation. There is no independence hypothesis on
the decisions made by the observer. -/
theorem bound {β M : ℝ} (blocks : Finset R) (S : R → Finset I)
    (B : R → A × Bool → Finset (I → X))
    (hw : ∀ i x, 0 ≤ w i x) (hw1 : ∀ i, ∑ x, w i x = 1)
    (hβ : 0 ≤ β) (hp : ∀ r, Pairs (weight w) (B r) β)
    (hd : ∀ r s, r ≠ s → Disjoint (S r) (S s))
    {f : (I → X) → ℝ} (hM : ∀ z, f z ≤ M)
    (hf : ∀ r ∈ blocks, Opposed (S r) (B r) f) :
    ∑ z, weight w z * f z ≤ (1 - 2 * Fintype.card A * β) ^ blocks.card * M := by
  classical
  induction blocks using Finset.induction_on generalizing M f with
  | empty =>
    simp only [card_empty,pow_zero,one_mul]
    refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hM z) (weight_nonneg hw z)).trans ?_
    rw [← sum_mul,sum_weight hw1,one_mul]
  | @insert r rest hrest ih =>
    have hbound (z) : average w (S r) f z ≤ (1 - 2 * Fintype.card A * β) * M :=
      (hp r).contract (weight_nonneg hw) (sum_weight hw1) hβ
        (fun x => hM (replace (S r) z x)) (hf r (mem_insert_self _ _) z)
    have hrem (s) (hs : s ∈ rest) : Opposed (S s) (B s) (average w (S r) f) :=
      (hf s (mem_insert_of_mem hs)).average hw
        (hd s r (fun e => hrest (e ▸ hs)))
    rw [← mean_average hw1 (S r),card_insert_of_notMem hrest,pow_succ,mul_assoc]
    exact ih hbound hrem

end Product

end IndependentAmbiguity
