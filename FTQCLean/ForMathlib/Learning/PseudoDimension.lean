/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Pseudo-dimension (Pollard)

A class `F` of real-valued functions *pseudo-shatters* a finite set `S` if there are
thresholds `r : X → ℝ` such that every pattern `T ⊆ S` is cut out as
`{x ∈ S | r x < f x}` by some `f ∈ F`.  The pseudo-dimension is the largest pseudo-shattered
size; it is the real-valued analogue of the VC dimension used in regression learning bounds.

## Main results

* `PShatters.mono`, `PShatters.subset`: monotonicity.
* `pshatters_indicator_iff`: for `{0,1}`-valued classes pseudo-shattering is VC shattering.
* `PShatters.two_pow_le_card`: a finite class pseudo-shattering `S` has `≥ 2 ^ |S|` members.
* `PShatters.of_comp`: composing with a monotone `φ : ℝ → ℝ` cannot create new
  pseudo-shattered sets.
* `PShatters.card_le_finrank` (**Dudley**): a finite-dimensional vector space of functions
  pseudo-shatters no set larger than its dimension.
-/

open Finset

namespace Pseudo

variable {X : Type*}

/-- `F` pseudo-shatters `S` with some threshold function `r`. -/
def PShatters (F : Set (X → ℝ)) (S : Finset X) : Prop :=
  ∃ r : X → ℝ, ∀ T ⊆ S, ∃ f ∈ F, ∀ x ∈ S, (r x < f x ↔ x ∈ T)

theorem PShatters.mono {F G : Set (X → ℝ)} (hFG : F ⊆ G) {S : Finset X}
    (h : PShatters F S) : PShatters G S := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun T hT => ?_⟩
  obtain ⟨f, hf, hfT⟩ := hr T hT
  exact ⟨f, hFG hf, hfT⟩

theorem PShatters.subset {F : Set (X → ℝ)} {S S' : Finset X} (hS : S' ⊆ S)
    (h : PShatters F S) : PShatters F S' := by
  classical
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun T hT => ?_⟩
  obtain ⟨f, hf, hfT⟩ := hr T (hT.trans hS)
  exact ⟨f, hf, fun x hx => hfT x (hS hx)⟩

/-- **Binary case.**  For the `{0,1}`-valued indicators of a Boolean class `G`, pseudo-shattering
is VC shattering. -/
theorem pshatters_indicator_iff {G : Set (X → Bool)} {S : Finset X} :
    PShatters ((fun g x => if g x then (1 : ℝ) else 0) '' G) S ↔
      ∀ T ⊆ S, ∃ g ∈ G, ∀ x ∈ S, (g x = true ↔ x ∈ T) := by
  classical
  constructor
  · rintro ⟨r, hr⟩ T hT
    -- every threshold on `S` lies in `[0, 1)`
    have hr01 : ∀ x ∈ S, 0 ≤ r x ∧ r x < 1 := by
      intro x hx
      obtain ⟨_, ⟨g, -, rfl⟩, h1⟩ := hr {x} (by simpa using hx)
      obtain ⟨_, ⟨g', -, rfl⟩, h2⟩ := hr ∅ (empty_subset _)
      have a := (h1 x hx).2 (mem_singleton_self x)
      have b := mt (h2 x hx).1 (notMem_empty x)
      constructor
      · by_contra hc
        push Not at hc
        cases hg : g' x <;> simp [hg] at b <;> linarith
      · cases hg : g x <;> simp [hg] at a <;> linarith
    obtain ⟨_, ⟨g, hg, rfl⟩, hgT⟩ := hr T hT
    refine ⟨g, hg, fun x hx => ?_⟩
    rw [← hgT x hx]
    obtain ⟨h0, h1⟩ := hr01 x hx
    cases hgx : g x <;> simp [hgx] <;> linarith
  · intro h
    refine ⟨fun _ => 1 / 2, fun T hT => ?_⟩
    obtain ⟨g, hg, hgT⟩ := h T hT
    refine ⟨_, ⟨g, hg, rfl⟩, fun x hx => ?_⟩
    rw [← hgT x hx]
    cases hgx : g x <;> norm_num [hgx]

/-- **Counting.**  Distinct patterns need distinct functions, so a finite class pseudo-shattering
`S` has at least `2 ^ |S|` members. -/
theorem PShatters.two_pow_le_card {F : Finset (X → ℝ)} {S : Finset X}
    (h : PShatters (F : Set (X → ℝ)) S) : 2 ^ S.card ≤ F.card := by
  classical
  obtain ⟨r, hr⟩ := h
  choose g hg hgT using hr
  let G : Finset X → X → ℝ := fun T => if h : T ⊆ S then g T h else 0
  have hG : ∀ T (hT : T ⊆ S), G T = g T hT := fun T hT => by simp [G, hT]
  rw [← card_powerset]
  refine card_le_card_of_injOn G (fun T hT => ?_) ?_
  · have hT := mem_powerset.1 hT
    rw [hG T hT]
    exact hg T hT
  intro T hT T' hT' he
  have hT := mem_powerset.1 hT
  have hT' := mem_powerset.1 hT'
  have he' : g T hT = g T' hT' := by rw [← hG T hT, ← hG T' hT']; exact he
  ext x
  by_cases hx : x ∈ S
  · rw [← hgT T hT x hx, ← hgT T' hT' x hx, he']
  · exact ⟨fun h => absurd (hT h) hx, fun h => absurd (hT' h) hx⟩

/-- **Monotone transformations.**  If `φ ∘ F` pseudo-shatters `S` for a monotone `φ`, so does
`F`: the new thresholds are the largest values of the shattering functions lying below the
old thresholds.  Hence `Pdim (φ ∘ F) ≤ Pdim F`. -/
theorem PShatters.of_comp {F : Set (X → ℝ)} {φ : ℝ → ℝ} (hφ : Monotone φ) {S : Finset X}
    (h : PShatters ((fun f => φ ∘ f) '' F) S) : PShatters F S := by
  classical
  obtain ⟨r, hr⟩ := h
  have hr' : ∀ T ⊆ S, ∃ f ∈ F, ∀ x ∈ S, (r x < φ (f x) ↔ x ∈ T) := by
    intro T hT
    obtain ⟨_, ⟨f, hf, rfl⟩, hfT⟩ := hr T hT
    exact ⟨f, hf, hfT⟩
  choose g hg hgT using hr'
  let G : Finset X → X → ℝ := fun T => if h : T ⊆ S then g T h else 0
  have hG : ∀ T (hT : T ⊆ S), G T = g T hT := fun T hT => by simp [G, hT]
  have hne : ∀ x, (S.powerset.filter fun T => x ∉ T).Nonempty :=
    fun x => ⟨∅, mem_filter.2 ⟨empty_mem_powerset S, notMem_empty x⟩⟩
  refine ⟨fun x => (S.powerset.filter fun T => x ∉ T).sup' (hne x) fun T => G T x,
    fun T hT => ⟨G T, by rw [hG T hT]; exact hg T hT, fun x hx => ?_⟩⟩
  constructor
  · intro hlt
    by_contra hxT
    exact (lt_irrefl _) (hlt.trans_le (le_sup' (fun T => G T x)
      (mem_filter.2 ⟨mem_powerset.2 hT, hxT⟩)))
  · intro hxT
    refine (sup'_lt_iff _).2 fun T' hT' => ?_
    obtain ⟨hT'S, hxT'⟩ := mem_filter.1 hT'
    have hT'S := mem_powerset.1 hT'S
    rw [hG T hT, hG T' hT'S]
    have a := (hgT T hT x hx).2 hxT
    have b := mt (hgT T' hT'S x hx).1 hxT'
    by_contra hc
    push Not at hc b
    exact absurd (a.trans_le (hφ hc)) (not_lt.2 b)

/-- **Dudley's theorem.**  A finite-dimensional vector space `F` of real functions
pseudo-shatters no set with more than `dim F` points. -/
theorem PShatters.card_le_finrank {F : Submodule ℝ (X → ℝ)} [FiniteDimensional ℝ F]
    {S : Finset X} (h : PShatters (F : Set (X → ℝ)) S) : S.card ≤ Module.finrank ℝ F := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ := h
  -- restriction of `F` to `S` is not onto `S → ℝ`
  let ρ : F →ₗ[ℝ] (S → ℝ) := (LinearMap.funLeft ℝ ℝ (Subtype.val : S → X)).comp F.subtype
  have hlt' : LinearMap.range ρ < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 := LinearMap.finrank_range_le ρ
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  obtain ⟨φ, hφ0, hφ⟩ := (LinearMap.range ρ).exists_le_ker_of_lt_top hlt'
  -- coefficients of the annihilating functional
  set a : S → ℝ := fun i => φ (Pi.single i 1) with ha
  have hφa : ∀ v, φ v = ∑ i, a i * v i := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    refine sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, ha, mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  have hzero : ∀ f ∈ F, ∑ i : S, a i * f i = 0 := by
    intro f hf
    have := hφ ⟨⟨f, hf⟩, rfl⟩
    rw [LinearMap.mem_ker, hφa] at this
    simpa [ρ, LinearMap.funLeft] using this
  obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hφ0 (LinearMap.ext fun v => by rw [hφa]; simp [hall])
  -- normalise the sign so that `b i₀ > 0`
  set b : S → ℝ := if 0 < a i₀ then a else -a with hb
  have hb0 : 0 < b i₀ := by
    rw [hb]; split_ifs with hp
    · exact hp
    · simp only [Pi.neg_apply, neg_pos]; exact lt_of_le_of_ne (not_lt.1 hp) hi₀
  have hbz : ∀ f ∈ F, ∑ i : S, b i * f i = 0 := by
    intro f hf
    rw [hb]; split_ifs
    · exact hzero f hf
    · simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, hzero f hf, neg_zero]
  -- pattern `T₊ = {b > 0}` and pattern `T₋ = {b ≤ 0}`
  obtain ⟨f, hf, hfT⟩ := hr (S.filter fun x => ∃ hx : x ∈ S, 0 < b ⟨x, hx⟩) (filter_subset _ _)
  obtain ⟨g, hg, hgT⟩ := hr (S.filter fun x => ∃ hx : x ∈ S, b ⟨x, hx⟩ ≤ 0) (filter_subset _ _)
  have hpos : 0 < ∑ i : S, b i * (f i - r i) := by
    refine sum_pos' (fun i _ => ?_) ⟨i₀, mem_univ _, ?_⟩
    · rcases lt_or_ge 0 (b i) with h | h
      · have := (hfT i i.property).2 (mem_filter.2 ⟨i.property, i.property, h⟩)
        exact mul_nonneg h.le (by linarith)
      · have := mt (hfT i i.property).1 fun hm => by
          obtain ⟨_, _, h'⟩ := mem_filter.1 hm
          linarith
        push Not at this
        exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
    · have := (hfT i₀ i₀.property).2 (mem_filter.2 ⟨i₀.property, i₀.property, hb0⟩)
      exact mul_pos hb0 (by linarith)
  have hneg : ∑ i : S, b i * (g i - r i) ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    rcases lt_or_ge 0 (b i) with h | h
    · have := mt (hgT i i.property).1 fun hm => by
        obtain ⟨_, _, h'⟩ := mem_filter.1 hm
        linarith
      push Not at this
      exact mul_nonpos_of_nonneg_of_nonpos h.le (by linarith)
    · have := (hgT i i.property).2 (mem_filter.2 ⟨i.property, i.property, h⟩)
      exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
  have e1 : ∑ i : S, b i * (f i - r i) = -∑ i : S, b i * r i := by
    simp only [mul_sub, sum_sub_distrib, hbz f hf, zero_sub]
  have e2 : ∑ i : S, b i * (g i - r i) = -∑ i : S, b i * r i := by
    simp only [mul_sub, sum_sub_distrib, hbz g hg, zero_sub]
  linarith

end Pseudo
