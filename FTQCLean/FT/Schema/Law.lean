/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ThresholdTheorem

/-!
# Finite laws and total variation distance

A law on a finite type `α` is a function `α → ℝ`; the total variation distance of two laws is
half their `ℓ¹` distance, `totalVariationDistance` of QICLean, written `tvDist`. This file
collects the facts about finite laws that the simulation arguments use: mixtures and the
coupling bound.

## Main statements

* `ComposableFT.pushforward_comp`: the pushforward along a composite is the iterated
  pushforward.
* `ComposableFT.isProbDist_mixture`: a mixture of probability laws is a probability law.
* `ComposableFT.tvDist_mixture_le_of_agree`: two mixtures whose weights and components agree
  outside a bad event are within half the bad weights in total variation.
* `ComposableFT.tvDist_mixture_mixture_le`: **the coupling bound** for two mixtures with the same
  weights: if the components agree outside a bad event, the mixtures are within the weight of
  the bad event. With constant second components this is `tvDist_mixture_le_pred`; with point
  masses it is `tvDist_pushforward_le_of_agree`.
* `ComposableFT.tvDist_pushforward_le_of_agree`: the laws of two random variables on one sample
  space are within the weight of the event that they differ.
* `ComposableFT.tvDist_le_of_mul_le`: total variation from a pointwise lower bound.
* `ComposableFT.tvDist_comp_equiv`: invariance under relabelling.

The data processing inequality (`ComposableFT.tvDist_pushforward_le`) and the mixture coupling
bounds against a fixed law (`ComposableFT.tvDist_mixture_le_pred`,
`ComposableFT.tvDist_mixture_le`) are in `FTQCLean.FT.ThresholdTheorem`.
-/

open Finset

namespace ComposableFT

/-- The pushforward along a composite is the iterated pushforward. -/
theorem pushforward_comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq γ] (g : α → β) (h : β → γ) (μ : α → ℝ) :
    pushforward (h ∘ g) μ = pushforward h (pushforward g μ) := by
  funext z
  simp only [pushforward]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := univ.filter fun y => h y = z)
    (s := univ.filter fun x => (h ∘ g) x = z) (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun y hy => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hy ⊢
  constructor
  · exact fun h' => h'.2
  · intro hx
    exact ⟨by rw [hx]; exact hy, hx⟩

variable {Ω α β : Type*} [Fintype Ω] [Fintype α]

/-- A mixture `∑ ω, w ω • μ ω` of probability laws with probability weights is a probability
law. -/
theorem isProbDist_mixture {w : Ω → ℝ} (hw : IsProbDist w) {μ : Ω → α → ℝ}
    (hμ : ∀ ω, IsProbDist (μ ω)) : IsProbDist fun x ↦ ∑ ω, w ω * μ ω x where
  nonneg x := sum_nonneg fun ω _ ↦ mul_nonneg (hw.nonneg ω) ((hμ ω).nonneg x)
  sum_eq_one := by
    rw [sum_comm]
    simp_rw [← mul_sum, (hμ _).sum_eq_one, mul_one, hw.sum_eq_one]

/-- **Two mixtures that agree outside a bad event** are within half the total weight of the bad
event in total variation: the weights `a ω`, `a' ω` are nonnegative, the components `μ ω`,
`ν ω` are probability laws, and outside the bad event the weights and the components agree. -/
theorem tvDist_mixture_le_of_agree {a a' : Ω → ℝ}
    (ha : ∀ ω, 0 ≤ a ω) (ha' : ∀ ω, 0 ≤ a' ω) {μ ν : Ω → α → ℝ} (hμ : ∀ ω, IsProbDist (μ ω))
    (hν : ∀ ω, IsProbDist (ν ω)) (bad : Ω → Prop) [DecidablePred bad]
    (hgood : ∀ ω, ¬ bad ω → a ω = a' ω ∧ μ ω = ν ω) :
    tvDist (fun x => ∑ ω, a ω * μ ω x) (fun x => ∑ ω, a' ω * ν ω x) ≤
      (∑ ω with bad ω, a ω + ∑ ω with bad ω, a' ω) / 2 := by
  have hdiff : ∀ x, ∑ ω, a ω * μ ω x - ∑ ω, a' ω * ν ω x =
      ∑ ω with bad ω, (a ω * μ ω x - a' ω * ν ω x) := by
    intro x
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : bad ω
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, (hgood ω h).1, (hgood ω h).2, sub_self]
  rw [tvDist_eq_half_mul]
  calc (1 / 2) * ∑ x, |∑ ω, a ω * μ ω x - ∑ ω, a' ω * ν ω x|
      ≤ (1 / 2) * ∑ x, ∑ ω with bad ω, (a ω * μ ω x + a' ω * ν ω x) := by
        gcongr with x
        rw [hdiff x]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
        have h1 := mul_nonneg (ha ω) ((hμ ω).nonneg x)
        have h2 := mul_nonneg (ha' ω) ((hν ω).nonneg x)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = (∑ ω with bad ω, a ω + ∑ ω with bad ω, a' ω) / 2 := by
        rw [sum_comm, ← sum_add_distrib]
        simp only [sum_add_distrib, ← mul_sum, (hμ _).sum_eq_one, (hν _).sum_eq_one, mul_one]
        ring

/-- **The coupling bound.** Let `μ ω` and `ν ω` be probability laws that agree for every `ω`
outside a bad event. Then the mixtures `∑ ω, w ω • μ ω` and `∑ ω, w ω • ν ω` with nonnegative
weights are within the weight of the bad event in total variation (`w` need not be
normalized). -/
theorem tvDist_mixture_mixture_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {μ ν : Ω → α → ℝ}
    (hμ : ∀ ω, IsProbDist (μ ω)) (hν : ∀ ω, IsProbDist (ν ω)) (bad : Ω → Prop)
    [DecidablePred bad] (hgood : ∀ ω, ¬ bad ω → μ ω = ν ω) :
    tvDist (fun x ↦ ∑ ω, w ω * μ ω x) (fun x ↦ ∑ ω, w ω * ν ω x) ≤ ∑ ω with bad ω, w ω :=
  (tvDist_mixture_le_of_agree hw0 hw0 hμ hν bad fun ω h ↦ ⟨rfl, hgood ω h⟩).trans
    (add_self_div_two _).le

/-- **The coupling bound for random variables.** The laws `pushforward f w` and
`pushforward g w` of two random variables `f`, `g` on one sample space with nonnegative weight
`w` are within the weight of the event `f ≠ g` in total variation. -/
theorem tvDist_pushforward_le_of_agree [DecidableEq α] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (f g : Ω → α) :
    tvDist (pushforward f w) (pushforward g w) ≤ ∑ ω with f ω ≠ g ω, w ω := by
  have hmix : ∀ h : Ω → α,
      pushforward h w = fun x ↦ ∑ ω, w ω * if h ω = x then (1 : ℝ) else 0 := by
    intro h
    funext x
    simp [pushforward, sum_filter]
  rw [hmix f, hmix g]
  refine tvDist_mixture_mixture_le hw0 (fun ω ↦ ?_) (fun ω ↦ ?_) (fun ω ↦ f ω ≠ g ω)
    fun ω h ↦ ?_
  · exact ⟨fun x ↦ by positivity, by simp⟩
  · exact ⟨fun x ↦ by positivity, by simp⟩
  · rw [not_not.1 h]

/-- **Total variation from a lower bound** (Zhou et al., arXiv:2406.17653v2, proof of SI
Theorem 10): if two probability laws satisfy `q a (1 - b a) ≤ p a` with `b ≥ 0`, they are within
`∑ q a b a` in total variation. -/
theorem tvDist_le_of_mul_le {p q b : α → ℝ} (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (hb0 : ∀ a, 0 ≤ b a) (hpq : ∀ a, q a * (1 - b a) ≤ p a) :
    tvDist p q ≤ ∑ a, q a * b a := by
  rw [tvDist_eq_half_mul]
  have h : ∀ a, |p a - q a| ≤ (p a - q a) + 2 * (q a * b a) := by
    intro a
    have hqb := mul_nonneg (hq0 a) (hb0 a)
    have := hpq a
    rw [abs_le]
    constructor <;> nlinarith
  calc (1 / 2) * ∑ a, |p a - q a| ≤ (1 / 2) * ∑ a, ((p a - q a) + 2 * (q a * b a)) := by
        gcongr with a
        exact h a
    _ = ∑ a, q a * b a := by
      rw [sum_add_distrib, sum_sub_distrib, hp1, hq1, ← mul_sum]
      ring

/-- The total variation distance is invariant under a relabelling of the underlying type. -/
theorem tvDist_comp_equiv [Fintype β] (e : α ≃ β) (P Q : β → ℝ) :
    tvDist (fun a ↦ P (e a)) (fun a ↦ Q (e a)) = tvDist P Q := by
  rw [tvDist_eq_half_mul, tvDist_eq_half_mul, e.sum_comp fun b ↦ |P b - Q b|]

end ComposableFT
