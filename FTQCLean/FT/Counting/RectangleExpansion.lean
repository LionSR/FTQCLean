/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.OrderedFaultExpansion
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# Recursive norm suppression for genuinely ordered rectangle products

Each child rectangle is a factor in an ordered product in the same
operator algebra. Under that factorization premise, the bad summands
contract at a superlinear rate. This file does not infer a product
factorization for interleaved physical rectangles sharing a subsystem.
-/

namespace FTQCLean.OrderedFaultExpansion

variable {E : Type}

/-- Regular rectangle with physical factor data at each leaf.
The type tracks exact depth without choosing a global linear ordering
between unrelated trees. Inside each parent, children are ordered by
their index. -/
def Rectangle (E : Type) (arity : Nat) : Nat → Type
  | 0 => Split E
  | r + 1 => Fin arity → Rectangle E arity r

/-- Collapse each coherent rectangle to its full operator and its bad
part. Every child product is in a fixed order. -/
def Rectangle.collapse [Ring E] {arity : Nat} (k : Nat) :
    {r : Nat} → Rectangle E arity r → Split E
  | 0, x => x
  | _r + 1, children =>
      let factors := List.ofFn (fun i => collapse k (children i))
      ⟨fullProduct factors, badSum factors (k + 1)⟩

/-- Local operator norm premise on the primitive leaves. -/
def Rectangle.LeafBound [Norm E] {arity : Nat} (δ : ℝ) :
    {r : Nat} → Rectangle E arity r → Prop
  | 0, x => ‖x.full‖ ≤ 1 ∧ ‖x.bad‖ ≤ δ
  | _r + 1, children => ∀ i, LeafBound δ (children i)

/-- A single step coefficient for an a priori physical error budget.
Once every level stays below `δ`, the good-factor inflation can be
bounded at that same scale rather than accumulated over the physical
volume. -/
noncomputable def coefficient (arity k : Nat) (δ : ℝ) : ℝ :=
  arity.choose (k + 1) * (1 + δ) ^ (arity - (k + 1))

theorem coefficient_nonneg (arity k : Nat) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ coefficient arity k δ := by
  unfold coefficient
  positivity

theorem step_le_coefficient {arity k : Nat} {δ ε : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ δ) :
    (arity.choose (k + 1) : ℝ) * ε ^ (k + 1) * (1 + ε) ^ (arity - (k + 1)) ≤
      coefficient arity k δ * ε ^ (k + 1) := by
  rw [coefficient, mul_right_comm]
  have hh : (1 + ε) ^ (arity - (k + 1)) ≤ (1 + δ) ^ (arity - (k + 1)) :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right hle 1) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (pow_nonneg hε _)

/-- Closed analytic envelope of the bad part. The hypothesis on δ is
the ordered variant of the source's contracted one-level coefficient.
Positive `k` gives a doubly-exponential exponent. -/
theorem Rectangle.collapse_norm_bounds [NormedRing E] [NormOneClass E]
    {arity k r : Nat} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : coefficient arity k δ * δ ^ k ≤ 1)
    (x : Rectangle E arity r) (hx : x.LeafBound δ) :
    ‖(x.collapse k).full‖ ≤ 1 ∧
      ‖(x.collapse k).bad‖ ≤
        (fun q : ℝ => coefficient arity k δ * q ^ (k + 1))^[r] δ := by
  let c := coefficient arity k δ
  let step : ℝ → ℝ := fun q => c * q ^ (k + 1)
  have hc : 0 ≤ c := coefficient_nonneg _ _ hδ
  have window (n : Nat) : 0 ≤ step^[n] δ ∧ step^[n] δ ≤ δ := by
    induction n with
    | zero => exact ⟨hδ, le_rfl⟩
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        constructor
        · exact mul_nonneg hc (pow_nonneg ih.1 _)
        · calc
            step (step^[n] δ) ≤ step δ :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ih.1 ih.2 _) hc
            _ = δ * (c * δ ^ k) := by simp only [step, pow_succ]; ring
            _ ≤ δ := mul_le_of_le_one_right hδ hsmall
  induction r with
  | zero => exact hx
  | succ r ih =>
      let factors := List.ofFn (fun i => (x i).collapse k)
      have goodBound : ∀ p ∈ factors, ‖p.full‖ ≤ 1 := by
        intro p hp
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact (ih (x i) (hx i)).1
      have badBound : ∀ p ∈ factors, ‖p.bad‖ ≤ step^[r] δ := by
        intro p hp
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact (ih (x i) (hx i)).2
      refine ⟨norm_fullProduct_le_one factors goodBound, ?_⟩
      change ‖badSum factors (k + 1)‖ ≤ step^[r + 1] δ
      rw [Function.iterate_succ_apply']
      apply (norm_badSum_le factors (k + 1) (window r).1 goodBound badBound).trans
      simpa only [factors, List.length_ofFn] using
        (step_le_coefficient (arity := arity) (k := k) (window r).1 (window r).2)

/-- The good part of a rectangle need not be a contraction. It is
bounded by one plus the error envelope of that rectangle. -/
theorem Rectangle.norm_good_collapse_le [NormedRing E] [NormOneClass E]
    {arity k r : Nat} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : coefficient arity k δ * δ ^ k ≤ 1)
    (x : Rectangle E arity r) (hx : x.LeafBound δ) :
    ‖(x.collapse k).good‖ ≤ 1 +
      (fun q : ℝ => coefficient arity k δ * q ^ (k + 1))^[r] δ := by
  obtain ⟨hf, hb⟩ := x.collapse_norm_bounds hδ hsmall hx
  exact (norm_sub_le _ _).trans (add_le_add hf hb)

/-- For an ordered circuit of already collapsed rectangles, one bad
rectangle is enough to place a term in the failing part. -/
theorem norm_circuit_bad_le [NormedRing E] [NormOneClass E]
    (rectangles : List (Split E)) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ p ∈ rectangles, ‖p.full‖ ≤ 1)
    (hb : ∀ p ∈ rectangles, ‖p.bad‖ ≤ ε) :
    ‖pathMass rectangles 1‖ ≤
      rectangles.length * ε * (1 + ε) ^ (rectangles.length - 1) := by
  rw [← badSum_eq_pathMass]
  simpa only [Nat.choose_one_right, pow_one] using norm_badSum_le rectangles 1 hε hf hb

open Finset
open scoped BigOperators

/-- Uniform envelope for comparing different choices of the primitive
factor maps at each depth. -/
theorem Rectangle.norm_bad_collapse_le_exponent [NormedRing E] [NormOneClass E]
    {arity k r : Nat} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : coefficient arity k δ * δ ^ k ≤ 1)
    (x : Rectangle E arity r) (hx : x.LeafBound δ) :
    ‖(x.collapse k).bad‖ ≤ δ * (coefficient arity k δ * δ ^ k) ^
      (∑ j ∈ range r, (k + 1) ^ j) := by
  exact (x.collapse_norm_bounds hδ hsmall hx).2.trans_eq (iterate_mul_pow _ _ _ _)

/-- The normalized estimate converges to zero for a fixed sufficiently
small primitive bound. -/
theorem envelope_tendsto_zero {arity k : Nat} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : coefficient arity k δ * δ ^ k < 1) :
    Filter.Tendsto (fun r : Nat => δ * (coefficient arity k δ * δ ^ k) ^
      (∑ j ∈ range r, (k + 1) ^ j)) Filter.atTop (nhds 0) := by
  have hc := mul_nonneg (coefficient_nonneg arity k hδ) (pow_nonneg hδ k)
  simpa only [mul_zero] using (tendsto_pow_sum_range_pow hc hsmall k).const_mul δ

end FTQCLean.OrderedFaultExpansion
