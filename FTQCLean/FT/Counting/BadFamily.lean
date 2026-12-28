/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum

/-!
# Composable bad-family calculus and abstract Peierls percolation bounds

A *bad family* `F : BadFamily Ω` is a finite collection of finite sets of fault locations (the
minimal or sufficient fault configurations that trigger failure). A fault path `X` *avoids* `F`
if it contains no member of `F`, and the *weight enumerator* of `F` at rates `p : Ω → ℝ` is
`∑ f ∈ F, ∏ i ∈ f, p i`.

Bad families form a composable calculus under union (`sum`), disjoint-sum product (`prod`), and
substitution (`comp`), matching the weight-enumerator algebra of He, Nguyen, and Pattison:
* avoiding `F.sum G` means avoiding both `F` and `G`, with subadditive enumerators;
* avoiding `F.prod G` means avoiding `F` on the left component or `G` on the right component, with
  exact multiplicative enumerators;
* avoiding `F.comp G` holds whenever the indices whose inner bad family is not avoided still avoid
  the outer family `F`, and for pairwise-disjoint inner families the composite enumerator is at
  most `F.enumerator (fun i => (G i).enumerator p)`.

Under any local stochastic noise distribution `w` with rates `p`, the probability of failing to
avoid `F` is at most `F.enumerator p`. Instantiating this interface with half-faulty clusters
yields the abstract Peierls percolation bound both for pure Pauli noise (decay parameter
`2 * λ * √p`) and for joint heralded-erasure and Pauli noise on `Bool × Ω` (decay parameter
`λ * (p_E + 2 * √p_P)`).

Sources:
* Z. He, Q. T. Nguyen, C. A. Pattison, *Composable fault tolerance* (`2508.08246v2`),
  Section 2 (Definitions 2.1–2.9, Propositions 2.6, 2.8) and Proposition 5.2;
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Theorem 3;
* H. Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing* (`2406.17653v2`),
  SI Theorem 10.

## Main definitions

* `BadFamily Ω`: a finite family of finite subsets of `Ω`.
* `BadFamily.Avoiding`, `BadFamily.enumerator`, `BadFamily.LE`: avoidance, weight enumerator, and
  dominance preorder on bad families.
* `BadFamily.sum`, `BadFamily.prod`, `BadFamily.comp`: composable union, disjoint product, and
  substitution of bad families.
* `BadFamily.halfBad`: the cluster-halving bad family for pure Pauli noise.
* `erasurePauliRate`, `erasureSet`, `pauliSet`: joint heralded-erasure and Pauli fault model on
  `Bool × Ω`.
* `BadFamily.erasureHalfBad`: the cluster-halving bad family for joint erasure and Pauli noise.

## Main statements

* `BadFamily.le_iff_exists_subset`: characterization of bad-family dominance.
* `BadFamily.avoiding_sum_iff`, `BadFamily.enumerator_sum_le`, `BadFamily.enumerator_sum_eq`.
* `BadFamily.avoiding_prod_iff`, `BadFamily.enumerator_prod` (HNP Proposition 2.6).
* `BadFamily.avoiding_comp_iff`, `BadFamily.avoiding_comp_of`, `BadFamily.enumerator_comp_le`
  (HNP Proposition 2.8).
* `BadFamily.prob_not_avoiding_le` (HNP Proposition 5.2).
* `BadFamily.not_avoiding_halfBad_iff`, `BadFamily.enumerator_halfBad_le`,
  `BadFamily.prob_exists_halfFaulty_le`: abstract Peierls percolation bound (pure Pauli).
* `BadFamily.not_avoiding_erasureHalfBad_of`, `BadFamily.enumerator_erasureHalfBad_le`,
  `BadFamily.prob_exists_erasureHalfFaulty_le`: abstract Peierls percolation bound with heralded
  erasures.
-/

open Finset

/-- A *bad family* over a location type `Ω`: a finite collection of finite fault sets
(He–Nguyen–Pattison, Definition 2.1). -/
abbrev BadFamily (Ω : Type*) := Finset (Finset Ω)

/-- Rate function on `Bool × Ω` for joint heralded-erasure and Pauli noise: `(false, l)` models a
heralded erasure at location `l` (rate `pE`) and `(true, l)` models an unheralded Pauli fault at
location `l` (rate `pP`). -/
def erasurePauliRate {Ω : Type*} (pE pP : ℝ) (x : Bool × Ω) : ℝ :=
  if x.1 then pP else pE

@[simp]
theorem erasurePauliRate_false {Ω : Type*} (pE pP : ℝ) (l : Ω) :
    erasurePauliRate pE pP (false, l) = pE :=
  rfl

@[simp]
theorem erasurePauliRate_true {Ω : Type*} (pE pP : ℝ) (l : Ω) :
    erasurePauliRate pE pP (true, l) = pP :=
  rfl

/-- The set of erased locations in a joint erasure–Pauli fault path `Φ : Finset (Bool × Ω)`. -/
def erasureSet {Ω : Type*} (Φ : Finset (Bool × Ω)) : Finset Ω :=
  Φ.filterMap (fun x => if x.1 then none else some x.2) (by
    rintro ⟨b₁, l₁⟩ ⟨b₂, l₂⟩ l h₁ h₂
    cases b₁ <;> cases b₂ <;> simp_all)

/-- The set of Pauli-faulted locations in a joint erasure–Pauli fault path
`Φ : Finset (Bool × Ω)`. -/
def pauliSet {Ω : Type*} (Φ : Finset (Bool × Ω)) : Finset Ω :=
  Φ.filterMap (fun x => if x.1 then some x.2 else none) (by
    rintro ⟨b₁, l₁⟩ ⟨b₂, l₂⟩ l h₁ h₂
    cases b₁ <;> cases b₂ <;> simp_all)

@[simp]
theorem mem_erasureSet {Ω : Type*} {Φ : Finset (Bool × Ω)} {l : Ω} :
    l ∈ erasureSet Φ ↔ (false, l) ∈ Φ := by
  simp only [erasureSet, mem_filterMap]
  constructor
  · rintro ⟨⟨b, l'⟩, hx, h⟩
    cases b <;> simp_all
  · intro h
    exact ⟨(false, l), h, rfl⟩

@[simp]
theorem mem_pauliSet {Ω : Type*} {Φ : Finset (Bool × Ω)} {l : Ω} :
    l ∈ pauliSet Φ ↔ (true, l) ∈ Φ := by
  simp only [pauliSet, mem_filterMap]
  constructor
  · rintro ⟨⟨b, l'⟩, hx, h⟩
    cases b <;> simp_all
  · intro h
    exact ⟨(true, l), h, rfl⟩

namespace BadFamily

/-! ### Core definitions: avoidance, weight enumerators, and dominance -/

section Core

variable {Ω : Type*}

/-- A fault set `X` *avoids* the bad family `F` if `X` contains no member of `F`
(He–Nguyen–Pattison, Definition 2.1). -/
def Avoiding (F : BadFamily Ω) (X : Finset Ω) : Prop :=
  ∀ f ∈ F, ¬ f ⊆ X

instance instDecidableAvoiding [DecidableEq Ω] (F : BadFamily Ω) (X : Finset Ω) :
    Decidable (F.Avoiding X) :=
  inferInstanceAs (Decidable (∀ f ∈ F, ¬ f ⊆ X))

theorem Avoiding.mono {F : BadFamily Ω} {X Y : Finset Ω} (h : F.Avoiding X) (hYX : Y ⊆ X) :
    F.Avoiding Y :=
  fun f hf hfY => h f hf (hfY.trans hYX)

theorem not_avoiding_iff (F : BadFamily Ω) (X : Finset Ω) :
    ¬ F.Avoiding X ↔ ∃ f ∈ F, f ⊆ X := by
  simp [Avoiding]

/-- The *weight enumerator* of a bad family `F` at location rates `p : Ω → ℝ`
(He–Nguyen–Pattison, Definition 2.3). -/
def enumerator (F : BadFamily Ω) (p : Ω → ℝ) : ℝ :=
  ∑ f ∈ F, ∏ i ∈ f, p i

@[simp]
theorem enumerator_empty (p : Ω → ℝ) : (∅ : BadFamily Ω).enumerator p = 0 :=
  sum_empty

@[simp]
theorem enumerator_singleton (f : Finset Ω) (p : Ω → ℝ) :
    ({f} : BadFamily Ω).enumerator p = ∏ i ∈ f, p i :=
  sum_singleton _ _

theorem enumerator_nonneg (F : BadFamily Ω) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) :
    0 ≤ F.enumerator p :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hp i

theorem enumerator_mono (F : BadFamily Ω) {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hpq : ∀ i, p i ≤ q i) : F.enumerator p ≤ F.enumerator q :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun i _ => hp i) fun i _ => hpq i

theorem enumerator_le_of_subset {F G : BadFamily Ω} (hFG : F ⊆ G) {p : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) : F.enumerator p ≤ G.enumerator p :=
  sum_le_sum_of_subset_of_nonneg hFG fun _ _ _ => prod_nonneg fun i _ => hp i

theorem enumerator_biUnion_le {ι : Type*} [DecidableEq Ω] (s : Finset ι)
    (F : ι → BadFamily Ω) {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) :
    enumerator (s.biUnion F) p ≤ ∑ a ∈ s, (F a).enumerator p :=
  sum_biUnion_le_sum_of_nonneg s F (fun f => ∏ i ∈ f, p i) fun _ =>
    prod_nonneg fun i _ => hp i

/-- Dominance preorder on bad families: `F.LE G` means every fault path avoiding `G` also avoids
`F` (He–Nguyen–Pattison, Definition 2.9). -/
def LE (F G : BadFamily Ω) : Prop :=
  ∀ X : Finset Ω, G.Avoiding X → F.Avoiding X

theorem LE.refl (F : BadFamily Ω) : F.LE F :=
  fun _ h => h

theorem LE.trans {F G H : BadFamily Ω} (hFG : F.LE G) (hGH : G.LE H) : F.LE H :=
  fun X hH => hFG X (hGH X hH)

theorem LE.of_subset {F G : BadFamily Ω} (hFG : F ⊆ G) : F.LE G :=
  fun _ hG f hf => hG f (hFG hf)

/-- A bad family `F` is dominated by `G` if and only if every member of `F` contains some member
of `G` (He–Nguyen–Pattison, Definition 2.9). -/
theorem le_iff_exists_subset (F G : BadFamily Ω) :
    F.LE G ↔ ∀ f ∈ F, ∃ g ∈ G, g ⊆ f := by
  constructor
  · intro h f hf
    by_contra hnone
    push Not at hnone
    exact h f hnone f hf Subset.rfl
  · intro h X hG f hf hfX
    obtain ⟨g, hgG, hgf⟩ := h f hf
    exact hG g hgG (hgf.trans hfX)

end Core

/-! ### Composable algebra: sum, product, and substitution -/

section Algebra

variable {Ω Ω₁ Ω₂ : Type*}

/-- Sum (union, `⊞`) of two bad families on the same location set
(He–Nguyen–Pattison, Definition 2.5). -/
def sum [DecidableEq Ω] (F G : BadFamily Ω) : BadFamily Ω :=
  F ∪ G

/-- A fault set avoids `F.sum G` if and only if it avoids both `F` and `G`. -/
theorem avoiding_sum_iff [DecidableEq Ω] (F G : BadFamily Ω) (X : Finset Ω) :
    (F.sum G).Avoiding X ↔ F.Avoiding X ∧ G.Avoiding X := by
  simp only [Avoiding, sum, mem_union]
  constructor
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩
  · rintro ⟨hF, hG⟩ f (hf | hf)
    · exact hF f hf
    · exact hG f hf

/-- Subadditivity of weight enumerators under `BadFamily.sum`. -/
theorem enumerator_sum_le [DecidableEq Ω] (F G : BadFamily Ω) {p : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    (F.sum G).enumerator p ≤ F.enumerator p + G.enumerator p := by
  unfold enumerator sum
  have h := sum_union_inter (s₁ := F) (s₂ := G) (f := fun f => ∏ i ∈ f, p i)
  have hnonneg : 0 ≤ ∑ f ∈ F ∩ G, ∏ i ∈ f, p i :=
    sum_nonneg fun _ _ => prod_nonneg fun i _ => hp i
  linarith

/-- Additivity of weight enumerators under `BadFamily.sum` for disjoint bad families. -/
theorem enumerator_sum_eq [DecidableEq Ω] {F G : BadFamily Ω} (h : Disjoint F G)
    (p : Ω → ℝ) :
    (F.sum G).enumerator p = F.enumerator p + G.enumerator p :=
  sum_union h

/-- Dominance is monotone with respect to `BadFamily.sum`. -/
theorem LE.sum [DecidableEq Ω] {F₁ F₂ G₁ G₂ : BadFamily Ω} (h₁ : F₁.LE G₁)
    (h₂ : F₂.LE G₂) : (F₁.sum F₂).LE (G₁.sum G₂) := by
  intro X hX
  rw [avoiding_sum_iff] at hX ⊢
  exact ⟨h₁ X hX.1, h₂ X hX.2⟩

/-- Product (`⊛`) of two bad families on disjoint location sets `Ω₁ ⊕ Ω₂`
(He–Nguyen–Pattison, Definition 2.5). -/
def prod [DecidableEq Ω₁] [DecidableEq Ω₂] (F : BadFamily Ω₁) (G : BadFamily Ω₂) :
    BadFamily (Ω₁ ⊕ Ω₂) :=
  (F ×ˢ G).image fun fg => fg.1.map Function.Embedding.inl ∪ fg.2.map Function.Embedding.inr

private lemma map_inl_union_map_inr_injective [DecidableEq Ω₁] [DecidableEq Ω₂] :
    Function.Injective fun fg : Finset Ω₁ × Finset Ω₂ =>
      fg.1.map Function.Embedding.inl ∪ fg.2.map Function.Embedding.inr := by
  rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ h
  refine Prod.ext ?_ ?_
  · ext a
    simpa using Finset.ext_iff.mp h (Sum.inl a)
  · ext b
    simpa using Finset.ext_iff.mp h (Sum.inr b)

private lemma disjoint_map_inl_map_inr (f : Finset Ω₁) (g : Finset Ω₂) :
    Disjoint (f.map Function.Embedding.inl) (g.map Function.Embedding.inr) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx₁ hx₂
  obtain ⟨_, _, rfl⟩ := hx₁
  obtain ⟨_, _, hcontra⟩ := hx₂
  exact Sum.inr_ne_inl hcontra

theorem mem_prod [DecidableEq Ω₁] [DecidableEq Ω₂] {F : BadFamily Ω₁} {G : BadFamily Ω₂}
    {h : Finset (Ω₁ ⊕ Ω₂)} :
    h ∈ F.prod G ↔
      ∃ f ∈ F, ∃ g ∈ G,
        f.map Function.Embedding.inl ∪ g.map Function.Embedding.inr = h := by
  simp only [prod, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨f, g, ⟨hf, hg⟩, rfl⟩
    exact ⟨f, hf, g, hg, rfl⟩
  · rintro ⟨f, hf, g, hg, rfl⟩
    exact ⟨f, g, ⟨hf, hg⟩, rfl⟩

/-- A fault set `X` on `Ω₁ ⊕ Ω₂` avoids `F.prod G` if and only if its left restriction
avoids `F` or its right restriction avoids `G`. -/
theorem avoiding_prod_iff [DecidableEq Ω₁] [DecidableEq Ω₂] (F : BadFamily Ω₁)
    (G : BadFamily Ω₂) (X : Finset (Ω₁ ⊕ Ω₂)) :
    (F.prod G).Avoiding X ↔
      F.Avoiding (X.preimage Sum.inl Sum.inl_injective.injOn) ∨
        G.Avoiding (X.preimage Sum.inr Sum.inr_injective.injOn) := by
  have hsub : ∀ (f : Finset Ω₁) (g : Finset Ω₂),
      f.map Function.Embedding.inl ∪ g.map Function.Embedding.inr ⊆ X ↔
        f ⊆ X.preimage Sum.inl Sum.inl_injective.injOn ∧
          g ⊆ X.preimage Sum.inr Sum.inr_injective.injOn := by
    intro f g
    rw [union_subset_iff]
    constructor
    · rintro ⟨hf, hg⟩
      refine ⟨fun a ha => mem_preimage.mpr (hf (mem_map_of_mem _ ha)),
        fun b hb => mem_preimage.mpr (hg (mem_map_of_mem _ hb))⟩
    · rintro ⟨hf, hg⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        exact mem_preimage.mp (hf ha)
      · obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
        exact mem_preimage.mp (hg hb)
  constructor
  · intro h
    by_cases hF : F.Avoiding (X.preimage Sum.inl Sum.inl_injective.injOn)
    · exact Or.inl hF
    · right
      rw [not_avoiding_iff] at hF
      obtain ⟨f, hfF, hfX⟩ := hF
      intro g hgG hgX
      exact h _ (mem_prod.mpr ⟨f, hfF, g, hgG, rfl⟩) ((hsub f g).mpr ⟨hfX, hgX⟩)
  · rintro (hF | hG) h hh hX
    · obtain ⟨f, hfF, g, _, rfl⟩ := mem_prod.mp hh
      exact hF f hfF ((hsub f g).mp hX).1
    · obtain ⟨f, _, g, hgG, rfl⟩ := mem_prod.mp hh
      exact hG g hgG ((hsub f g).mp hX).2

/-- Dominance is monotone with respect to `BadFamily.prod`. -/
theorem LE.prod [DecidableEq Ω₁] [DecidableEq Ω₂] {F₁ G₁ : BadFamily Ω₁}
    {F₂ G₂ : BadFamily Ω₂} (h₁ : F₁.LE G₁) (h₂ : F₂.LE G₂) :
    (F₁.prod F₂).LE (G₁.prod G₂) := by
  intro X hX
  rw [avoiding_prod_iff] at hX ⊢
  exact hX.imp (h₁ _) (h₂ _)

/-- Exact multiplicativity of weight enumerators under `BadFamily.prod`
(He–Nguyen–Pattison, Proposition 2.6). -/
theorem enumerator_prod [DecidableEq Ω₁] [DecidableEq Ω₂] (F : BadFamily Ω₁)
    (G : BadFamily Ω₂) (p₁ : Ω₁ → ℝ) (p₂ : Ω₂ → ℝ) :
    (F.prod G).enumerator (Sum.elim p₁ p₂) = F.enumerator p₁ * G.enumerator p₂ := by
  unfold enumerator prod
  rw [sum_image (fun _ _ _ _ h => map_inl_union_map_inr_injective h)]
  have hterm : ∀ fg : Finset Ω₁ × Finset Ω₂,
      ∏ x ∈ fg.1.map Function.Embedding.inl ∪ fg.2.map Function.Embedding.inr,
          Sum.elim p₁ p₂ x =
        (∏ a ∈ fg.1, p₁ a) * (∏ b ∈ fg.2, p₂ b) := by
    intro fg
    rw [prod_union (disjoint_map_inl_map_inr fg.1 fg.2), prod_map, prod_map]
    simp
  simp_rw [hterm]
  rw [sum_product]
  simp_rw [← mul_sum, ← sum_mul]

/-- Substitution (`•`) of inner bad families `G : Ω₁ → BadFamily Ω₂` into an outer bad
family `F : BadFamily Ω₁` (He–Nguyen–Pattison, Definition 2.7). -/
def comp [DecidableEq Ω₁] [DecidableEq Ω₂] (F : BadFamily Ω₁)
    (G : Ω₁ → BadFamily Ω₂) : BadFamily Ω₂ :=
  F.biUnion fun f => (f.pi G).image fun c => f.attach.biUnion fun i => c i.val i.property

theorem mem_comp [DecidableEq Ω₁] [DecidableEq Ω₂] {F : BadFamily Ω₁}
    {G : Ω₁ → BadFamily Ω₂} {h : Finset Ω₂} :
    h ∈ F.comp G ↔
      ∃ f ∈ F, ∃ c : Ω₁ → Finset Ω₂,
        (∀ i ∈ f, c i ∈ G i) ∧ f.biUnion c = h := by
  simp only [comp, mem_biUnion, mem_image, mem_pi]
  constructor
  · rintro ⟨f, hf, c, hc, rfl⟩
    refine ⟨f, hf, fun i => if hi : i ∈ f then c i hi else ∅, ?_, ?_⟩
    · intro i hi
      simp [hi, hc i hi]
    · ext x
      simp only [mem_biUnion, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, hi, hx⟩
        simp only [hi, dite_true] at hx
        exact ⟨i, hi, hx⟩
      · rintro ⟨i, hi, hx⟩
        exact ⟨i, hi, by simp [hi, hx]⟩
  · rintro ⟨f, hf, c, hc, rfl⟩
    refine ⟨f, hf, fun i _ => c i, fun i hi => hc i hi, ?_⟩
    ext x
    simp

/-- A fault set `X` avoids `F.comp G` if and only if the set of outer indices whose inner bad
family is not avoided by `X` still avoids `F`. -/
theorem avoiding_comp_iff [Fintype Ω₁] [DecidableEq Ω₁] [DecidableEq Ω₂]
    (F : BadFamily Ω₁) (G : Ω₁ → BadFamily Ω₂) (X : Finset Ω₂) :
    (F.comp G).Avoiding X ↔ F.Avoiding (univ.filter fun i => ¬ (G i).Avoiding X) := by
  constructor
  · intro hcomp f hf hsub
    have hchoice : ∀ i ∈ f, ∃ g ∈ G i, g ⊆ X := fun i hi => by
      have hbad : ¬ (G i).Avoiding X := (mem_filter.mp (hsub hi)).2
      exact (not_avoiding_iff (G i) X).mp hbad
    classical
    let c : Ω₁ → Finset Ω₂ := fun i =>
      if hi : i ∈ f then Classical.choose (hchoice i hi) else ∅
    have hcG : ∀ i ∈ f, c i ∈ G i := fun i hi => by
      simp only [c, hi, dite_true]
      exact (Classical.choose_spec (hchoice i hi)).1
    have hcX : f.biUnion c ⊆ X := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      simp only [c, hi, dite_true] at hxi
      exact (Classical.choose_spec (hchoice i hi)).2 hxi
    exact hcomp _ (mem_comp.mpr ⟨f, hf, c, hcG, rfl⟩) hcX
  · intro hF h hh hX
    obtain ⟨f, hf, c, hcG, rfl⟩ := mem_comp.mp hh
    refine hF f hf fun i hi => mem_filter.mpr ⟨mem_univ i, ?_⟩
    exact (not_avoiding_iff (G i) X).mpr ⟨c i, hcG i hi, (subset_biUnion_of_mem c hi).trans hX⟩

/-- Avoidance of a composite bad family `F.comp G` from avoidance of the outer family `F`. -/
theorem avoiding_comp_of [Fintype Ω₁] [DecidableEq Ω₁] [DecidableEq Ω₂]
    {F : BadFamily Ω₁} {G : Ω₁ → BadFamily Ω₂} {X : Finset Ω₂}
    (h : F.Avoiding (univ.filter fun i => ¬ (G i).Avoiding X)) :
    (F.comp G).Avoiding X :=
  (avoiding_comp_iff F G X).mpr h

/-- Dominance is monotone with respect to `BadFamily.comp`. -/
theorem LE.comp [DecidableEq Ω₁] [DecidableEq Ω₂]
    {F₁ F₂ : BadFamily Ω₁} {G₁ G₂ : Ω₁ → BadFamily Ω₂}
    (hF : F₁.LE F₂) (hG : ∀ i, (G₁ i).LE (G₂ i)) :
    (F₁.comp G₁).LE (F₂.comp G₂) := by
  rw [le_iff_exists_subset] at hF ⊢
  intro h hh
  obtain ⟨f₁, hf₁, c₁, hc₁, rfl⟩ := mem_comp.mp hh
  obtain ⟨f₂, hf₂, hf₂₁⟩ := hF f₁ hf₁
  have hchoice : ∀ i ∈ f₂, ∃ g ∈ G₂ i, g ⊆ c₁ i := fun i hi =>
    (le_iff_exists_subset (G₁ i) (G₂ i)).mp (hG i) (c₁ i) (hc₁ i (hf₂₁ hi))
  classical
  let c₂ : Ω₁ → Finset Ω₂ := fun i =>
    if hi : i ∈ f₂ then Classical.choose (hchoice i hi) else ∅
  refine ⟨f₂.biUnion c₂, mem_comp.mpr ⟨f₂, hf₂, c₂, ?_, rfl⟩, ?_⟩
  · intro i hi
    simp only [c₂, hi, dite_true]
    exact (Classical.choose_spec (hchoice i hi)).1
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    simp only [c₂, hi, dite_true] at hxi
    exact mem_biUnion.mpr ⟨i, hf₂₁ hi, (Classical.choose_spec (hchoice i hi)).2 hxi⟩

/-- Weight-enumerator composition bound: when the inner bad families `G i` have pairwise disjoint
members, the enumerator of `F.comp G` at `p` is at most the enumerator of `F` evaluated at the
inner enumerators `(G i).enumerator p` (He–Nguyen–Pattison, Proposition 2.8). -/
theorem enumerator_comp_le [DecidableEq Ω₁] [DecidableEq Ω₂] (F : BadFamily Ω₁)
    (G : Ω₁ → BadFamily Ω₂) {p : Ω₂ → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hdisj : ∀ i₁ i₂, i₁ ≠ i₂ → ∀ g₁ ∈ G i₁, ∀ g₂ ∈ G i₂,
      Disjoint g₁ g₂) :
    (F.comp G).enumerator p ≤ F.enumerator fun i => (G i).enumerator p := by
  have hprod_nonneg : ∀ h : Finset Ω₂, 0 ≤ ∏ j ∈ h, p j :=
    fun _ => prod_nonneg fun j _ => hp j
  unfold enumerator comp
  calc ∑ h ∈ F.biUnion
          (fun f => (f.pi G).image fun c => f.attach.biUnion fun i => c i.val i.property),
        ∏ j ∈ h, p j
      ≤ ∑ f ∈ F, ∑ h ∈ (f.pi G).image (fun c => f.attach.biUnion fun i => c i.val i.property),
          ∏ j ∈ h, p j :=
        sum_biUnion_le_sum_of_nonneg F _ _ hprod_nonneg
    _ ≤ ∑ f ∈ F, ∑ c ∈ f.pi G, ∏ j ∈ f.attach.biUnion (fun i => c i.val i.property), p j :=
        sum_le_sum fun f _ => sum_image_le_sum_of_nonneg (f.pi G) _ _ hprod_nonneg
    _ = ∑ f ∈ F, ∑ c ∈ f.pi G, ∏ i ∈ f.attach, ∏ j ∈ c i.val i.property, p j := by
        refine sum_congr rfl fun f _ => sum_congr rfl fun c hc => ?_
        rw [prod_biUnion]
        intro i₁ _ i₂ _ hne
        exact hdisj i₁.val i₂.val (fun h => hne (Subtype.ext h))
          _ (mem_pi.mp hc i₁.val i₁.property) _ (mem_pi.mp hc i₂.val i₂.property)
    _ = ∑ f ∈ F, ∏ i ∈ f, ∑ g ∈ G i, ∏ j ∈ g, p j := by
        refine sum_congr rfl fun f _ => (prod_sum f G fun _ g => ∏ j ∈ g, p j).symm

end Algebra

/-! ### Probability bound under local stochastic noise -/

section Probability

variable {Ω : Type*}

/-- Under local stochastic noise with rates `p`, the probability that a fault path fails to avoid
a bad family `F` is at most the weight enumerator `F.enumerator p`
(He–Nguyen–Pattison, Proposition 5.2). -/
theorem prob_not_avoiding_le [Fintype Ω] [DecidableEq Ω] {w : Finset Ω → ℝ} {p : Ω → ℝ}
    (h : IsLocalStochastic w p) (F : BadFamily Ω) :
    ∑ Φ with ¬ F.Avoiding Φ, w Φ ≤ F.enumerator p :=
  h.sum_le_sum_of_exists_subset (fun Φ => ¬ F.Avoiding Φ) F fun Φ hΦ =>
    (not_avoiding_iff F Φ).mp hΦ

/-- If `F` is dominated by `G`, then the probability of failing to avoid `F` under local
stochastic noise is at most the weight enumerator of `G`. -/
theorem prob_not_avoiding_le_of_le [Fintype Ω] [DecidableEq Ω] {w : Finset Ω → ℝ}
    {p : Ω → ℝ} (h : IsLocalStochastic w p) {F G : BadFamily Ω} (hFG : F.LE G) :
    ∑ Φ with ¬ F.Avoiding Φ, w Φ ≤ G.enumerator p := by
  calc ∑ Φ with ¬ F.Avoiding Φ, w Φ
      ≤ ∑ Φ with ¬ G.Avoiding Φ, w Φ :=
        sum_le_sum_of_subset_of_nonneg
          (fun Φ hΦ => mem_filter.mpr
            ⟨mem_univ Φ, fun hG => (mem_filter.mp hΦ).2 (hFG Φ hG)⟩)
          fun Φ _ _ => h.nonneg Φ
    _ ≤ G.enumerator p := prob_not_avoiding_le h G

end Probability

/-! ### Elementary combinatorial and geometric-sum helpers -/

section Helpers

private lemma choose_half_mul_pow_le (s : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (s.choose ((s + 1) / 2) : ℝ) * p ^ ((s + 1) / 2) ≤ (2 * Real.sqrt p) ^ s := by
  have hchoose_nat : s.choose ((s + 1) / 2) ≤ 2 ^ s := by
    calc s.choose ((s + 1) / 2)
        ≤ ∑ k ∈ range (s + 1), s.choose k :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      _ = 2 ^ s := Nat.sum_range_choose s
  have hchoose : (s.choose ((s + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ s := by
    exact_mod_cast hchoose_nat
  have hpow : p ^ ((s + 1) / 2) ≤ (Real.sqrt p) ^ s := by
    calc p ^ ((s + 1) / 2)
        = ((Real.sqrt p) ^ 2) ^ ((s + 1) / 2) := by rw [Real.sq_sqrt hp0]
      _ = (Real.sqrt p) ^ (2 * ((s + 1) / 2)) := (pow_mul _ _ _).symm
      _ ≤ (Real.sqrt p) ^ s :=
          pow_le_pow_of_le_one (Real.sqrt_nonneg p) (Real.sqrt_le_one.mpr hp1) (by omega)
  rw [mul_pow]
  exact mul_le_mul hchoose hpow (pow_nonneg hp0 _) (by positivity)

private lemma sum_Icc_pow_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d N : ℕ) :
    ∑ s ∈ Icc d N, r ^ s ≤ r ^ d / (1 - r) := by
  rcases lt_or_ge N d with hNd | hdN
  · rw [Icc_eq_empty (not_le.mpr hNd), sum_empty]
    exact div_nonneg (pow_nonneg hr0 d) (sub_pos.mpr hr1).le
  · have hsub : ∑ s ∈ Icc d N, r ^ s = r ^ d * ∑ j ∈ range (N + 1 - d), r ^ j := by
      rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, mul_sum]
      exact sum_congr rfl fun j _ => pow_add r d j
    rw [hsub, ← mul_one_div (r ^ d)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 d)
    rw [le_div_iff₀ (sub_pos.mpr hr1)]
    have hgeom : ∀ k : ℕ, (∑ j ∈ range k, r ^ j) * (1 - r) = 1 - r ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ, add_mul, ih]; ring
    linarith [hgeom (N + 1 - d), pow_nonneg hr0 (N + 1 - d)]

/-- Sum exponential bounds by grouping witnesses of equal cost. The cost may
be cardinality, or the minimum number of faults in a witness. -/
lemma sum_by_size_le_geom {α : Type*} (𝒞 : Finset α) (size : α → ℕ)
    {f : α → ℝ} {q A lam : ℝ} {d : ℕ}
    (hq0 : 0 ≤ q) (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hr : lam * q < 1)
    (hf : ∀ C ∈ 𝒞, f C ≤ q ^ size C)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => size C = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ size C) :
    ∑ C ∈ 𝒞, f C ≤ A * (lam * q) ^ d / (1 - lam * q) := by
  set N := 𝒞.sup size
  calc ∑ C ∈ 𝒞, f C
      ≤ ∑ C ∈ 𝒞, q ^ size C := sum_le_sum fun C hC => hf C hC
    _ = ∑ s ∈ Icc d N, ∑ C ∈ 𝒞.filter (fun C => size C = s), q ^ size C := by
        rw [← sum_fiberwise_of_maps_to fun C hC =>
          mem_Icc.mpr ⟨hd C hC, le_sup (f := size) hC⟩]
    _ = ∑ s ∈ Icc d N, (#(𝒞.filter fun C => size C = s) : ℝ) * q ^ s := by
        refine sum_congr rfl fun s _ => ?_
        calc ∑ C ∈ 𝒞.filter (fun C => size C = s), q ^ size C
            = ∑ _C ∈ 𝒞.filter (fun C => size C = s), q ^ s :=
              sum_congr rfl fun C hC => by rw [(mem_filter.mp hC).2]
          _ = (#(𝒞.filter fun C => size C = s) : ℝ) * q ^ s := by
              rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Icc d N, (A * lam ^ s) * q ^ s :=
        sum_le_sum fun s hs =>
          mul_le_mul_of_nonneg_right (hcount s (mem_Icc.mp hs).1) (pow_nonneg hq0 s)
    _ = A * ∑ s ∈ Icc d N, (lam * q) ^ s := by
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by rw [mul_pow, mul_assoc]
    _ ≤ A * ((lam * q) ^ d / (1 - lam * q)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_pow_le_div (mul_nonneg hlam hq0) hr d N) hA
    _ = A * (lam * q) ^ d / (1 - lam * q) := (mul_div_assoc A _ _).symm

/-- Sum fixed-cluster exponential bounds by grouping clusters of equal size. -/
lemma sum_cluster_le_geom {Ω : Type*} (𝒞 : Finset (Finset Ω))
    {f : Finset Ω → ℝ} {q A lam : ℝ} {d : ℕ}
    (hq0 : 0 ≤ q) (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hr : lam * q < 1)
    (hf : ∀ C ∈ 𝒞, f C ≤ q ^ C.card)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    ∑ C ∈ 𝒞, f C ≤ A * (lam * q) ^ d / (1 - lam * q) :=
  sum_by_size_le_geom 𝒞 Finset.card hq0 hA hlam hr hf hcount hd

end Helpers

/-! ### Abstract Peierls percolation bound (pure Pauli) -/

section PurePeierls

variable {Ω : Type*}

/-- The cluster-halving bad family associated to a family `𝒞` of clusters: every subset of
cardinality `⌈|C| / 2⌉` of a cluster `C ∈ 𝒞`. -/
def halfBad [DecidableEq Ω] (𝒞 : Finset (Finset Ω)) : BadFamily Ω :=
  𝒞.biUnion fun C => C.powersetCard ((C.card + 1) / 2)

/-- A fault path `Φ` fails to avoid `halfBad 𝒞` if and only if some cluster `C ∈ 𝒞` has at
least half of its locations faulty (`|C| ≤ 2 * |C ∩ Φ|`). -/
theorem not_avoiding_halfBad_iff [DecidableEq Ω] (𝒞 : Finset (Finset Ω)) (Φ : Finset Ω) :
    ¬ (halfBad 𝒞).Avoiding Φ ↔ ∃ C ∈ 𝒞, C.card ≤ 2 * (C ∩ Φ).card := by
  rw [not_avoiding_iff]
  simp only [halfBad, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨S, ⟨C, hC, hSC, hcard⟩, hSΦ⟩
    refine ⟨C, hC, ?_⟩
    have hle : (C.card + 1) / 2 ≤ (C ∩ Φ).card :=
      hcard ▸ card_le_card (subset_inter hSC hSΦ)
    omega
  · rintro ⟨C, hC, hle⟩
    obtain ⟨S, hS, hcard⟩ :=
      exists_subset_card_eq (show (C.card + 1) / 2 ≤ (C ∩ Φ).card by omega)
    exact ⟨S, ⟨C, hC, hS.trans inter_subset_left, hcard⟩, hS.trans inter_subset_right⟩

/-- Abstract Peierls weight-enumerator bound for half-faulty clusters under uniform fault rate `p`
(Gottesman, `1310.2984v3`, Theorem 3; Zhou et al., `2406.17653v2`, SI Theorem 10). -/
theorem enumerator_halfBad_le [DecidableEq Ω] (𝒞 : Finset (Finset Ω))
    {p A lam : ℝ} {d : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hr : 2 * lam * Real.sqrt p < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    (halfBad 𝒞).enumerator (fun _ => p) ≤
      A * (2 * lam * Real.sqrt p) ^ d / (1 - 2 * lam * Real.sqrt p) := by
  have hmul_eq : lam * (2 * Real.sqrt p) = 2 * lam * Real.sqrt p := by ring
  calc (halfBad 𝒞).enumerator (fun _ => p)
      ≤ ∑ C ∈ 𝒞, enumerator (C.powersetCard ((C.card + 1) / 2)) (fun _ => p) :=
        enumerator_biUnion_le 𝒞 (fun C => C.powersetCard ((C.card + 1) / 2)) fun _ => hp0
    _ ≤ A * (lam * (2 * Real.sqrt p)) ^ d / (1 - lam * (2 * Real.sqrt p)) := by
        refine sum_cluster_le_geom 𝒞 (mul_nonneg zero_le_two (Real.sqrt_nonneg p)) hA hlam
          (hmul_eq.symm ▸ hr) ?_ hcount hd
        intro C _
        have henum : enumerator (C.powersetCard ((C.card + 1) / 2)) (fun _ => p) =
            (C.card.choose ((C.card + 1) / 2) : ℝ) * p ^ ((C.card + 1) / 2) := by
          unfold enumerator
          calc ∑ S ∈ C.powersetCard ((C.card + 1) / 2), ∏ _i ∈ S, p
              = ∑ _S ∈ C.powersetCard ((C.card + 1) / 2), p ^ ((C.card + 1) / 2) :=
                sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2]
            _ = (C.card.choose ((C.card + 1) / 2) : ℝ) * p ^ ((C.card + 1) / 2) := by
                rw [sum_const, card_powersetCard, nsmul_eq_mul]
        rw [henum]
        exact choose_half_mul_pow_le C.card hp0 hp1
    _ = A * (2 * lam * Real.sqrt p) ^ d / (1 - 2 * lam * Real.sqrt p) := by rw [hmul_eq]

/-- Abstract Peierls percolation bound under local stochastic noise: if the clusters of size
`s ≥ d` in `𝒞` number at most `A * lam ^ s` and `2 * lam * √p < 1`, then the probability that
some cluster in `𝒞` has at least half of its locations faulty is at most
`A * (2 * lam * √p) ^ d / (1 - 2 * lam * √p)`. -/
theorem prob_exists_halfFaulty_le [Fintype Ω] [DecidableEq Ω]
    {w : Finset Ω → ℝ} {p A lam : ℝ} {d : ℕ}
    (h : IsLocalStochastic w (fun _ => p)) (𝒞 : Finset (Finset Ω))
    (hp1 : p ≤ 1) (hA : 0 ≤ A) (hlam : 0 ≤ lam) (hr : 2 * lam * Real.sqrt p < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ 2 * (C ∩ Φ).card, w Φ ≤
      A * (2 * lam * Real.sqrt p) ^ d / (1 - 2 * lam * Real.sqrt p) := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨x⟩ := hΩ
    have hp0 : 0 ≤ p := h.rate_nonneg x
    calc ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ 2 * (C ∩ Φ).card, w Φ
        = ∑ Φ with ¬ (halfBad 𝒞).Avoiding Φ, w Φ := by
          refine sum_congr ?_ fun _ _ => rfl
          ext Φ
          simp [not_avoiding_halfBad_iff]
      _ ≤ (halfBad 𝒞).enumerator (fun _ => p) := prob_not_avoiding_le h (halfBad 𝒞)
      _ ≤ A * (2 * lam * Real.sqrt p) ^ d / (1 - 2 * lam * Real.sqrt p) :=
          enumerator_halfBad_le 𝒞 hp0 hp1 hA hlam hr hcount hd
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have hr0 : 0 ≤ 2 * lam * Real.sqrt p := by positivity
    have h1r : 0 < 1 - 2 * lam * Real.sqrt p := sub_pos.mpr hr
    rcases 𝒞.eq_empty_or_nonempty with rfl | ⟨C₀, hC₀⟩
    · simp only [notMem_empty, false_and, exists_false, filter_false, sum_empty]
      exact div_nonneg (mul_nonneg hA (pow_nonneg hr0 d)) h1r.le
    · have hC₀_empty : C₀ = ∅ := eq_empty_of_isEmpty C₀
      have hd0 : d = 0 := by
        simpa [hC₀_empty] using hd C₀ hC₀
      subst hd0
      have h1A : (1 : ℝ) ≤ A := by
        have hfilt : C₀ ∈ 𝒞.filter fun C => C.card = 0 :=
          mem_filter.mpr ⟨hC₀, by simp [hC₀_empty]⟩
        have hpos : (1 : ℝ) ≤ (#(𝒞.filter fun C => C.card = 0) : ℝ) := by
          exact_mod_cast card_pos.mpr ⟨C₀, hfilt⟩
        simpa using hpos.trans (hcount 0 le_rfl)
      have hsum_le_one :
          ∑ Φ with ∃ C ∈ 𝒞, C.card ≤ 2 * (C ∩ Φ).card, w Φ ≤ 1 := by
        rw [← h.sum_eq_one]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ => h.nonneg Φ
      have hA_le : A ≤ A * (2 * lam * Real.sqrt p) ^ 0 / (1 - 2 * lam * Real.sqrt p) := by
        rw [pow_zero, mul_one, le_div_iff₀ h1r]
        nlinarith
      exact hsum_le_one.trans (h1A.trans hA_le)

end PurePeierls

/-! ### Abstract Peierls percolation bound with heralded erasures -/

section ErasurePeierls

variable {Ω : Type*}

private def erasureEmb : Ω ↪ Bool × Ω :=
  ⟨Prod.mk false, fun _ _ h => (Prod.mk.inj h).2⟩

private def pauliEmb : Ω ↪ Bool × Ω :=
  ⟨Prod.mk true, fun _ _ h => (Prod.mk.inj h).2⟩

private lemma disjoint_erasureEmb_pauliEmb (S_E S_P : Finset Ω) :
    Disjoint (S_E.map erasureEmb) (S_P.map pauliEmb) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_map, erasureEmb, pauliEmb] at hx₁ hx₂
  obtain ⟨_, _, rfl⟩ := hx₁
  obtain ⟨_, _, hcontra⟩ := hx₂
  cases (Prod.mk.inj hcontra).1

private lemma map_erasure_union_pauli_subset_iff [DecidableEq Ω] (S_E S_P : Finset Ω)
    (Φ : Finset (Bool × Ω)) :
    S_E.map erasureEmb ∪ S_P.map pauliEmb ⊆ Φ ↔
      S_E ⊆ erasureSet Φ ∧ S_P ⊆ pauliSet Φ := by
  rw [union_subset_iff]
  constructor
  · rintro ⟨hE, hP⟩
    refine ⟨fun l hl => mem_erasureSet.mpr (hE (mem_map_of_mem erasureEmb hl)),
      fun l hl => mem_pauliSet.mpr (hP (mem_map_of_mem pauliEmb hl))⟩
  · rintro ⟨hE, hP⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_map.mp hx
      exact mem_erasureSet.mp (hE hl)
    · obtain ⟨l, hl, rfl⟩ := mem_map.mp hx
      exact mem_pauliSet.mp (hP hl)

private lemma prod_erasurePauliRate_union [DecidableEq Ω] (S_E S_P : Finset Ω) (pE pP : ℝ) :
    ∏ x ∈ S_E.map erasureEmb ∪ S_P.map pauliEmb, erasurePauliRate pE pP x =
      pE ^ S_E.card * pP ^ S_P.card := by
  rw [prod_union (disjoint_erasureEmb_pauliEmb S_E S_P), prod_map, prod_map]
  change (∏ _x ∈ S_E, pE) * (∏ _x ∈ S_P, pP) = pE ^ S_E.card * pP ^ S_P.card
  rw [prod_const, prod_const]

/-- Under a joint local stochastic erasure–Pauli noise distribution with rates `pE` and `pP`, the
probability that `S_E` are erased and `S_P` have Pauli faults is at most
`pE ^ #S_E * pP ^ #S_P`. -/
theorem prob_erasure_pauli_subset_le [Fintype Ω] [DecidableEq Ω]
    {w : Finset (Bool × Ω) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP)) (S_E S_P : Finset Ω) :
    ∑ Φ with S_E ⊆ erasureSet Φ ∧ S_P ⊆ pauliSet Φ, w Φ ≤
      pE ^ S_E.card * pP ^ S_P.card := by
  calc ∑ Φ with S_E ⊆ erasureSet Φ ∧ S_P ⊆ pauliSet Φ, w Φ
      = ∑ Φ with S_E.map erasureEmb ∪ S_P.map pauliEmb ⊆ Φ, w Φ := by
        refine sum_congr ?_ fun _ _ => rfl
        ext Φ
        simp [map_erasure_union_pauli_subset_iff]
    _ ≤ ∏ x ∈ S_E.map erasureEmb ∪ S_P.map pauliEmb, erasurePauliRate pE pP x :=
        h.sum_superset_le _
    _ = pE ^ S_E.card * pP ^ S_P.card := prod_erasurePauliRate_union S_E S_P pE pP

/-- The joint heralded-erasure and Pauli cluster-halving bad family associated to a family `𝒞` of
clusters: for each `C ∈ 𝒞`, each erased subset `S_E ⊆ C`, and each Pauli subset `S_P ⊆ C \ S_E`
of cardinality `⌈(|C| - |S_E|) / 2⌉`, include `(false, S_E) ∪ (true, S_P)`. -/
def erasureHalfBad [DecidableEq Ω] (𝒞 : Finset (Finset Ω)) : BadFamily (Bool × Ω) :=
  𝒞.biUnion fun C =>
    C.powerset.biUnion fun S_E =>
      ((C \ S_E).powersetCard ((C.card - S_E.card + 1) / 2)).image fun S_P =>
        S_E.map erasureEmb ∪ S_P.map pauliEmb

/-- If some cluster `C ∈ 𝒞` satisfies `|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|`, where `E` and `F`
are the erased and Pauli-faulted sets of `Φ`, then `Φ` fails to avoid
`erasureHalfBad 𝒞`. -/
theorem not_avoiding_erasureHalfBad_of [DecidableEq Ω]
    {𝒞 : Finset (Finset Ω)} {Φ : Finset (Bool × Ω)} {C : Finset Ω} (hC : C ∈ 𝒞)
    (hcard :
      C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card) :
    ¬ (erasureHalfBad 𝒞).Avoiding Φ := by
  rw [not_avoiding_iff]
  set S_E : Finset Ω := C ∩ erasureSet Φ
  have hS_E_sub : S_E ⊆ C := inter_subset_left
  have hsdiff : C \ S_E = C \ erasureSet Φ := by
    ext x
    simp [S_E]
  have hle : (C.card - S_E.card + 1) / 2 ≤ ((C \ S_E) ∩ pauliSet Φ).card := by
    rw [hsdiff]
    omega
  obtain ⟨S_P, hS_P_sub, hS_P_card⟩ := exists_subset_card_eq hle
  refine ⟨S_E.map erasureEmb ∪ S_P.map pauliEmb, ?_, ?_⟩
  · simp only [erasureHalfBad, mem_biUnion, mem_powerset, mem_image, mem_powersetCard]
    exact ⟨C, hC, S_E, hS_E_sub, S_P, ⟨hS_P_sub.trans inter_subset_left, hS_P_card⟩, rfl⟩
  · exact (map_erasure_union_pauli_subset_iff S_E S_P Φ).mpr
      ⟨inter_subset_right, hS_P_sub.trans inter_subset_right⟩

/-- Abstract Peierls weight-enumerator bound for joint heralded-erasure and Pauli noise with
erasure rate `pE` and Pauli rate `pP`: each cluster of size `s` contributes at most
`(pE + 2 * √pP) ^ s`, yielding the geometric tail bound with decay parameter
`lam * (pE + 2 * √pP)`. -/
theorem enumerator_erasureHalfBad_le [DecidableEq Ω] (𝒞 : Finset (Finset Ω))
    {pE pP A lam : ℝ} {d : ℕ}
    (hpE0 : 0 ≤ pE) (hpP0 : 0 ≤ pP) (hpP1 : pP ≤ 1) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hr : lam * (pE + 2 * Real.sqrt pP) < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    (erasureHalfBad 𝒞).enumerator (erasurePauliRate pE pP) ≤
      A * (lam * (pE + 2 * Real.sqrt pP)) ^ d / (1 - lam * (pE + 2 * Real.sqrt pP)) := by
  have hrate_nonneg : ∀ x : Bool × Ω, 0 ≤ erasurePauliRate pE pP x := by
    rintro ⟨b, l⟩
    cases b
    · exact hpE0
    · exact hpP0
  have hprod_nonneg : ∀ h : Finset (Bool × Ω), 0 ≤ ∏ x ∈ h, erasurePauliRate pE pP x :=
    fun _ => prod_nonneg fun x _ => hrate_nonneg x
  have hq0 : 0 ≤ pE + 2 * Real.sqrt pP :=
    add_nonneg hpE0 (mul_nonneg zero_le_two (Real.sqrt_nonneg pP))
  calc (erasureHalfBad 𝒞).enumerator (erasurePauliRate pE pP)
      ≤ ∑ C ∈ 𝒞, enumerator (C.powerset.biUnion fun S_E =>
          ((C \ S_E).powersetCard ((C.card - S_E.card + 1) / 2)).image fun S_P =>
            S_E.map erasureEmb ∪ S_P.map pauliEmb) (erasurePauliRate pE pP) :=
        enumerator_biUnion_le 𝒞 _ hrate_nonneg
    _ ≤ A * (lam * (pE + 2 * Real.sqrt pP)) ^ d / (1 - lam * (pE + 2 * Real.sqrt pP)) := by
        refine sum_cluster_le_geom 𝒞 hq0 hA hlam hr ?_ hcount hd
        intro C _
        calc enumerator (C.powerset.biUnion fun S_E =>
              ((C \ S_E).powersetCard ((C.card - S_E.card + 1) / 2)).image fun S_P =>
                S_E.map erasureEmb ∪ S_P.map pauliEmb) (erasurePauliRate pE pP)
            ≤ ∑ S_E ∈ C.powerset,
                enumerator (((C \ S_E).powersetCard ((C.card - S_E.card + 1) / 2)).image fun S_P =>
                  S_E.map erasureEmb ∪ S_P.map pauliEmb) (erasurePauliRate pE pP) :=
              enumerator_biUnion_le C.powerset _ hrate_nonneg
          _ ≤ ∑ S_E ∈ C.powerset,
                ∑ S_P ∈ (C \ S_E).powersetCard ((C.card - S_E.card + 1) / 2),
                  ∏ x ∈ S_E.map erasureEmb ∪ S_P.map pauliEmb, erasurePauliRate pE pP x :=
              sum_le_sum fun S_E _ => sum_image_le_sum_of_nonneg _ _ _ hprod_nonneg
          _ = ∑ S_E ∈ C.powerset, pE ^ S_E.card *
                (((C \ S_E).card.choose ((C.card - S_E.card + 1) / 2) : ℝ) *
                  pP ^ ((C.card - S_E.card + 1) / 2)) := by
              refine sum_congr rfl fun S_E _ => ?_
              calc ∑ S_P ∈ (C \ S_E).powersetCard ((C.card - S_E.card + 1) / 2),
                    ∏ x ∈ S_E.map erasureEmb ∪ S_P.map pauliEmb, erasurePauliRate pE pP x
                  = ∑ _S_P ∈ (C \ S_E).powersetCard ((C.card - S_E.card + 1) / 2),
                      pE ^ S_E.card * pP ^ ((C.card - S_E.card + 1) / 2) :=
                    sum_congr rfl fun S_P hS_P => by
                      rw [prod_erasurePauliRate_union, (mem_powersetCard.mp hS_P).2]
                _ = ((C \ S_E).card.choose ((C.card - S_E.card + 1) / 2) : ℝ) *
                      (pE ^ S_E.card * pP ^ ((C.card - S_E.card + 1) / 2)) := by
                    rw [sum_const, card_powersetCard, nsmul_eq_mul]
                _ = pE ^ S_E.card *
                      (((C \ S_E).card.choose ((C.card - S_E.card + 1) / 2) : ℝ) *
                        pP ^ ((C.card - S_E.card + 1) / 2)) := by ring
          _ ≤ ∑ S_E ∈ C.powerset,
                (∏ _i ∈ S_E, pE) * ∏ _i ∈ C \ S_E, (2 * Real.sqrt pP) := by
              refine sum_le_sum fun S_E hS_E => ?_
              have hcard_sdiff : (C \ S_E).card = C.card - S_E.card :=
                card_sdiff_of_subset (mem_powerset.mp hS_E)
              rw [prod_const, prod_const, hcard_sdiff]
              exact mul_le_mul_of_nonneg_left
                (choose_half_mul_pow_le (C.card - S_E.card) hpP0 hpP1) (pow_nonneg hpE0 _)
          _ = ∏ _i ∈ C, (pE + 2 * Real.sqrt pP) :=
              (prod_add (fun _ => pE) (fun _ => 2 * Real.sqrt pP) C).symm
          _ = (pE + 2 * Real.sqrt pP) ^ C.card := prod_const _

/-- Abstract Peierls percolation bound with heralded erasures under joint local stochastic noise:
if the clusters of size `s ≥ d` in `𝒞` number at most `A * lam ^ s` and
`lam * (pE + 2 * √pP) < 1`, then the probability that some cluster `C ∈ 𝒞` satisfies
`|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|` is at most
`A * (lam * (pE + 2 * √pP)) ^ d / (1 - lam * (pE + 2 * √pP))`. -/
theorem prob_exists_erasureHalfFaulty_le [Fintype Ω] [DecidableEq Ω]
    {w : Finset (Bool × Ω) → ℝ} {pE pP A lam : ℝ} {d : ℕ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP)) (𝒞 : Finset (Finset Ω))
    (hpE0 : 0 ≤ pE) (hpP0 : 0 ≤ pP) (hpP1 : pP ≤ 1) (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hr : lam * (pE + 2 * Real.sqrt pP) < 1)
    (hcount : ∀ s, d ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s)
    (hd : ∀ C ∈ 𝒞, d ≤ C.card) :
    ∑ Φ with ∃ C ∈ 𝒞,
        C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
        w Φ ≤
      A * (lam * (pE + 2 * Real.sqrt pP)) ^ d / (1 - lam * (pE + 2 * Real.sqrt pP)) := by
  calc ∑ Φ with ∃ C ∈ 𝒞,
        C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card, w Φ
      ≤ ∑ Φ with ¬ (erasureHalfBad 𝒞).Avoiding Φ, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        obtain ⟨C, hC, hcard⟩ := (mem_filter.mp hΦ).2
        exact mem_filter.mpr ⟨mem_univ Φ, not_avoiding_erasureHalfBad_of hC hcard⟩
    _ ≤ (erasureHalfBad 𝒞).enumerator (erasurePauliRate pE pP) :=
        prob_not_avoiding_le h (erasureHalfBad 𝒞)
    _ ≤ A * (lam * (pE + 2 * Real.sqrt pP)) ^ d / (1 - lam * (pE + 2 * Real.sqrt pP)) :=
        enumerator_erasureHalfBad_le 𝒞 hpE0 hpP0 hpP1 hA hlam hr hcount hd

end ErasurePeierls

end BadFamily
