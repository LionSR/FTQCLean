/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.SmallSetFlip.LocalStochasticSet
import FTQCLean.FT.Threshold.Noise.NoisyCircuit

/-!
# Tail bounds on random fault sets

A random set `X : Ω → Finset β` on a finite sample space with weight `w` satisfies the tail bound
of rate `p` when every set `A` is contained in `X` with weight at most `p ^ |A|`. This is the
predicate `SmallSetFlip.IsLocalStochasticSet w X p`; the present file collects the operations
that preserve it, so that the tail bound of a derived fault set (a restriction, an image, a
spread through a relation of bounded degree, the fault set of a coarser sample space) is obtained
from the bound on the fault set it comes from, with no independence assumed except in `prod`.

## Main statements

* `IsLocalStochasticSet.mono_set`: subsets of the random set.
* `IsLocalStochasticSet.image`: the image along a map whose fibres have at most `k` points has
  rate `k p`. Unions of finitely many random sets are images of a set on a disjoint union.
* `IsLocalStochasticSet.biUnion`: spreading through a relation of bounded degree `V`; rate
  `2 ^ V s` for `p ≤ s ^ V`.
* `IsLocalStochasticSet.pushforward_iff`, `IsLocalStochasticSet.pushforward`: the bound for a
  random set that factors through a map of sample spaces is the bound for the pushforward weight.
* `IsLocalStochasticSet.mixture`: convex combinations of weights.
* `IsLocalStochasticSet.prod`: independent random sets on a disjoint union.
* `SmallSetFlip.isLocalStochastic_const_iff`, `IsLocalStochastic.isLocalStochasticSet_of_le`,
  `AdvNoise.isLocalStochasticSet_path`: the tail bound for local stochastic weights on fault
  paths and for adversarial local stochastic noise.

Monotonicity in the rate (`IsLocalStochasticSet.mono_rate`), restriction along an embedding
(`IsLocalStochasticSet.comap`), images along embeddings (`IsLocalStochasticSet.map`), unions of
two random sets (`IsLocalStochasticSet.union`) and neighbourhoods
(`IsLocalStochasticSet.nbhd`) are proved where they are first used.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 14.1
(local stochastic noise); Fawzi, Grospellier, Leverrier, arXiv:1808.03821, §4.
-/

open Finset

namespace SmallSetFlip

namespace IsLocalStochasticSet

variable {Ω β γ : Type*} [Fintype Ω] [DecidableEq β] [DecidableEq γ]

/-- **Subsets.** A random set contained in a random set with a tail bound of rate `p` has a tail
bound of rate `p`. -/
theorem mono_set {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {X Y : Ω → Finset β} {p : ℝ}
    (hX : IsLocalStochasticSet w X p) (hYX : ∀ ω, Y ω ⊆ X ω) : IsLocalStochasticSet w Y p :=
  fun A ↦ (sum_le_sum_of_subset_of_nonneg
    (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2.trans (hYX ω)⟩)
    fun ω _ _ ↦ hw0 ω).trans (hX A)

/-- **Images along maps with bounded fibres.** If a random set `X` of `β` has a tail bound of
rate `p ≥ 0` and every fibre of `f : β → γ` has at most `k` points, then the image of `X` has a
tail bound of rate `k p`: a set `A ⊆ f (X)` is the image of a set of `|A|` points of `X`, one in
the fibre of each point of `A`, and there are at most `k ^ |A|` such choices. -/
theorem image [Fintype β] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {X : Ω → Finset β} {p : ℝ}
    (hX : IsLocalStochasticSet w X p) (hp : 0 ≤ p) (f : β → γ) {k : ℕ}
    (hk : ∀ c, #{b | f b = c} ≤ k) :
    IsLocalStochasticSet w (fun ω ↦ (X ω).image f) (k * p) := by
  classical
  intro A
  set S : Finset (A → β) := Fintype.piFinset fun c : A ↦ univ.filter fun b ↦ f b = c with hS
  have hinj : ∀ σ ∈ S, Function.Injective σ := by
    intro σ hσ c c' h
    have hc := (mem_filter.1 (Fintype.mem_piFinset.1 hσ c)).2
    have hc' := (mem_filter.1 (Fintype.mem_piFinset.1 hσ c')).2
    exact Subtype.ext (hc.symm.trans ((congrArg f h).trans hc'))
  have hcard : ∀ σ ∈ S, #(univ.image σ) = #A := fun σ hσ ↦ by
    rw [card_image_of_injective _ (hinj σ hσ), card_univ, Fintype.card_coe]
  have hcover : (univ.filter fun ω ↦ A ⊆ (X ω).image f) ⊆
      S.biUnion fun σ ↦ univ.filter fun ω ↦ univ.image σ ⊆ X ω := by
    intro ω hω
    have hA := (mem_filter.1 hω).2
    have hex : ∀ c : A, ∃ b ∈ X ω, f b = c := fun c ↦ mem_image.1 (hA c.property)
    choose σ hσX hσf using hex
    refine mem_biUnion.2 ⟨σ, Fintype.mem_piFinset.2 fun c ↦ mem_filter.2 ⟨mem_univ _, hσf c⟩,
      mem_filter.2 ⟨mem_univ _, fun b hb ↦ ?_⟩⟩
    obtain ⟨c, -, rfl⟩ := mem_image.1 hb
    exact hσX c
  have hS : (#S : ℝ) ≤ (k : ℝ) ^ #A := by
    rw [hS, Fintype.card_piFinset]
    have h : ∏ c : A, #(univ.filter fun b ↦ f b = c) ≤ k ^ #A := by
      refine (Finset.prod_le_pow_card (univ : Finset A) (fun c : A ↦ #{b | f b = c}) k
        fun c _ ↦ hk c).trans_eq ?_
      rw [card_univ, Fintype.card_coe]
    exact_mod_cast h
  calc ∑ ω with A ⊆ (X ω).image f, w ω
      ≤ ∑ ω ∈ S.biUnion (fun σ ↦ univ.filter fun ω ↦ univ.image σ ⊆ X ω), w ω :=
        sum_le_sum_of_subset_of_nonneg hcover fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ σ ∈ S, ∑ ω with univ.image σ ⊆ X ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ _σ ∈ S, p ^ #A := sum_le_sum fun σ hσ ↦ (hX _).trans_eq (by rw [hcard σ hσ])
    _ = #S * p ^ #A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ #A * p ^ #A := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = ((k : ℝ) * p) ^ #A := (mul_pow _ _ _).symm

/-- **Spreading through a relation of bounded degree.** Let every point `b` be related to the
set `N b` of at most `V` points, and every point `c` to at most `V` points `b` with `c ∈ N b`. If
`X` has a tail bound of rate `p ≤ s ^ V` on a probability space, then the set of points related
to a point of `X` has a tail bound of rate `2 ^ V s`. This is `IsLocalStochasticSet.nbhd` for
the relation `c ∈ N b`. -/
theorem biUnion [Fintype β] [Finite γ] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) {X : Ω → Finset β} {p s : ℝ} (hX : IsLocalStochasticSet w X p)
    (N : β → Finset γ) {V : ℕ} (hV1 : 1 ≤ V) (hN : ∀ b, #(N b) ≤ V)
    (hback : ∀ c, #{b | c ∈ N b} ≤ V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ V) :
    IsLocalStochasticSet w (fun ω ↦ (X ω).biUnion N) (2 ^ V * s) := by
  have := Fintype.ofFinite γ
  have h := hX.nbhd hw0 hw1 (fun c ↦ univ.filter fun b ↦ c ∈ N b) hV1 hback
    (fun b ↦ by simpa using hN b) hs0 hs1 hps
  have heq : (fun ω ↦ (X ω).biUnion N) =
      fun ω ↦ univ.filter fun c ↦ ∃ b ∈ X ω, b ∈ univ.filter fun b ↦ c ∈ N b := by
    funext ω
    ext c
    simp
  rw [heq]
  exact h

/-- The weight of an event of `ω' = g ω`, computed on `Ω` or on the pushforward weight
`ω' ↦ ∑_{g ω = ω'} w ω`. -/
theorem sum_filter_pushforward {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (w : Ω → ℝ)
    (g : Ω → Ω') (P : Ω' → Prop) [DecidablePred P] :
    ∑ ω' with P ω', ∑ ω with g ω = ω', w ω = ∑ ω with P (g ω), w ω := by
  rw [sum_filter, sum_filter, ← Finset.sum_fiberwise univ g fun ω ↦ if P (g ω) then w ω else 0]
  refine sum_congr rfl fun ω' _ ↦ ?_
  split_ifs with h
  · exact sum_congr rfl fun ω hω ↦ by simp [(mem_filter.1 hω).2, h]
  · exact (sum_eq_zero fun ω hω ↦ by simp [(mem_filter.1 hω).2, h]).symm

/-- **Pushforward along a map of sample spaces.** A random set `ω ↦ Y (g ω)` that factors
through `g : Ω → Ω'` has a tail bound of rate `p` if and only if `Y` has one for the pushforward
weight `ω' ↦ ∑_{g ω = ω'} w ω`. -/
theorem pushforward_iff {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (w : Ω → ℝ) (g : Ω → Ω')
    (Y : Ω' → Finset β) (p : ℝ) :
    IsLocalStochasticSet (fun ω' ↦ ∑ ω with g ω = ω', w ω) Y p ↔
      IsLocalStochasticSet w (fun ω ↦ Y (g ω)) p := by
  simp only [IsLocalStochasticSet, sum_filter_pushforward w g]

/-- **Pushforward along a map of sample spaces.** If `X` has a tail bound of rate `p` and
`X ω = Y (g ω)`, then `Y` has a tail bound of rate `p` for the pushforward weight. -/
theorem pushforward {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] {w : Ω → ℝ} {X : Ω → Finset β}
    {p : ℝ} (hX : IsLocalStochasticSet w X p) (g : Ω → Ω') (Y : Ω' → Finset β)
    (hY : ∀ ω, Y (g ω) = X ω) :
    IsLocalStochasticSet (fun ω' ↦ ∑ ω with g ω = ω', w ω) Y p :=
  (pushforward_iff w g Y p).2 fun A ↦ by simpa only [hY] using hX A

/-- **Mixtures.** A convex combination of weights for which a random set has a tail bound of
rate `p` is again such a weight. -/
theorem mixture {I : Type*} [Fintype I] {c : I → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    {w : I → Ω → ℝ} {X : Ω → Finset β} {p : ℝ} (h : ∀ i, IsLocalStochasticSet (w i) X p) :
    IsLocalStochasticSet (fun ω ↦ ∑ i, c i * w i ω) X p := by
  intro A
  calc ∑ ω with A ⊆ X ω, ∑ i, c i * w i ω = ∑ i, c i * ∑ ω with A ⊆ X ω, w i ω := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ ∑ i, c i * p ^ #A := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i A) (hc0 i)
    _ = p ^ #A := by rw [← sum_mul, hc1, one_mul]

/-- **Products.** Two independent random sets, on the product of their sample spaces, with tail
bounds of rate `p` give a random set of the disjoint union with a tail bound of rate `p`. -/
theorem prod {Ω₁ Ω₂ β₁ β₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq β₁] [DecidableEq β₂]
    {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (hw₁ : ∀ ω, 0 ≤ w₁ ω) (hw₂ : ∀ ω, 0 ≤ w₂ ω)
    {X₁ : Ω₁ → Finset β₁} {X₂ : Ω₂ → Finset β₂} {p : ℝ} (h₁ : IsLocalStochasticSet w₁ X₁ p)
    (h₂ : IsLocalStochasticSet w₂ X₂ p) :
    IsLocalStochasticSet (fun ω : Ω₁ × Ω₂ ↦ w₁ ω.1 * w₂ ω.2)
      (fun ω ↦ (X₁ ω.1).disjSum (X₂ ω.2)) p := by
  intro A
  simp_rw [subset_disjSum]
  calc ∑ ω : Ω₁ × Ω₂ with A.toLeft ⊆ X₁ ω.1 ∧ A.toRight ⊆ X₂ ω.2, w₁ ω.1 * w₂ ω.2
      = ∑ ω ∈ (univ.filter fun ω₁ ↦ A.toLeft ⊆ X₁ ω₁) ×ˢ
          (univ.filter fun ω₂ ↦ A.toRight ⊆ X₂ ω₂), w₁ ω.1 * w₂ ω.2 := by
        rw [← filter_product, univ_product_univ]
    _ = (∑ ω₁ with A.toLeft ⊆ X₁ ω₁, w₁ ω₁) * ∑ ω₂ with A.toRight ⊆ X₂ ω₂, w₂ ω₂ := by
        rw [sum_product, sum_mul_sum]
    _ ≤ p ^ #A.toLeft * p ^ #A.toRight :=
        mul_le_mul (h₁ _) (h₂ _) (sum_nonneg fun ω _ ↦ hw₂ ω)
          ((sum_nonneg fun ω _ ↦ hw₁ ω).trans (h₁ _))
    _ = p ^ #A := by rw [← pow_add, card_toLeft_add_card_toRight]

end IsLocalStochasticSet

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- A weight on fault paths is local stochastic with constant rate `p` if and only if it is a
probability distribution and the identity random set has a tail bound of rate `p`. -/
theorem isLocalStochastic_const_iff {w : Finset Loc → ℝ} {p : ℝ} :
    IsLocalStochastic w (fun _ ↦ p) ↔
      (∀ Φ, 0 ≤ w Φ) ∧ ∑ Φ, w Φ = 1 ∧ IsLocalStochasticSet w id p := by
  refine ⟨fun h ↦ ⟨h.nonneg, h.sum_eq_one, IsLocalStochastic.isLocalStochasticSet h⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, fun S ↦ ?_⟩⟩
  rw [prod_const]
  exact h2 S

/-- A weight on fault paths that is local stochastic with rates at most `q` gives the identity
random set a tail bound of rate `q`. -/
theorem IsLocalStochastic.isLocalStochasticSet_of_le {w : Finset Loc → ℝ} {p : Loc → ℝ}
    (h : IsLocalStochastic w p) {q : ℝ} (hpq : ∀ l, p l ≤ q) : IsLocalStochasticSet w id q :=
  IsLocalStochastic.isLocalStochasticSet (h.mono (q := fun _ ↦ q) hpq)

end SmallSetFlip

namespace AdvNoise

variable {Loc Out : Type*} [Fintype Out] [DecidableEq Loc] {N : NoisyCircuit Loc Out}
  {I : Type*} [Fintype I]

/-- The fault path of an adversarial local stochastic noise whose rates are at most `q` has a
tail bound of rate `q` on the hidden variable. -/
theorem isLocalStochasticSet_path (ν : AdvNoise N I) {q : ℝ} (hq : ∀ l, ν.rate l ≤ q) :
    SmallSetFlip.IsLocalStochasticSet ν.w ν.path q := fun A ↦
  (ν.sum_superset_le A).trans <| (prod_le_prod₀ (fun l _ ↦ ν.rate_nonneg l) fun l _ ↦ hq l).trans
    (prod_const q).le

end AdvNoise
