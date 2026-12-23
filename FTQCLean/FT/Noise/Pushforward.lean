/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Pushing local stochastic noise forward along a labelling of the faults

Several faults of a circuit can have the same effect on the detectors. Let `f : Loc → Option E`
label every location by its effect, with `none` for a fault without effect. If the noise on the
locations is local stochastic with rates `p`, then the set of labels that occur is local stochastic
with rates `linkRate f p e = ∑ l with f l = some e, p l`: the rate of a label is the sum of the
rates of its locations. No independence is used: a set `A` of labels can only occur if some choice
of one location for every label of `A` is faulty, and these locations are distinct.

This is the *line probability* of a matching graph (Fowler `1206.0800v2`, p. 2: "the total
probability of all single errors leading to detection events at the endpoints of the line").

## Main definitions

* `labelSet f Φ`: the labels of the locations in `Φ`.
* `linkRate f p e`: the sum of the rates of the locations with label `e`.
* `pushWeight f w`: the distribution of `labelSet f Φ` when `Φ` has distribution `w`.

## Main statements

* `IsLocalStochastic.sum_forall_mem_label_le`: the labels in `A` all occur with probability at most
  `∏ e ∈ A, linkRate f p e`.
* `IsLocalStochastic.pushWeight`: the pushed-forward noise is local stochastic with rates
  `linkRate f p`.
* `sum_fiber_le`: a family of locations whose label determines the location contributes at
  most the largest rate in the fibre.
-/

open Finset

variable {Loc E : Type*} [Fintype Loc] [DecidableEq Loc] [DecidableEq E]

/-- The rate of the label `e`: the sum of the rates of the locations with this label. -/
def linkRate (f : Loc → Option E) (p : Loc → ℝ) (e : E) : ℝ :=
  ∑ l with f l = some e, p l

omit [DecidableEq Loc] in
theorem linkRate_nonneg {f : Loc → Option E} {p : Loc → ℝ} (hp : ∀ l, 0 ≤ p l) (e : E) :
    0 ≤ linkRate f p e :=
  sum_nonneg fun l _ => hp l

omit [DecidableEq Loc] in
/-- A family of locations that are determined by their label contributes to the rate of `e` at
most a bound for the rates in the fibre of `e`. Stated for values in any ordered monoid, so that
it applies to integer multiples of a common rate. -/
theorem sum_fiber_le {M : Type*} [AddCommMonoid M] [PartialOrder M] {f : Loc → Option E}
    {u : Loc → M} {e : E} {B : M} (hB : 0 ≤ B)
    (hinj : ∀ l l', f l = some e → f l' = some e → l = l') (hu : ∀ l, f l = some e → u l ≤ B) :
    ∑ l with f l = some e, u l ≤ B := by
  classical
  by_cases h : ∃ l, f l = some e
  · obtain ⟨l, hl⟩ := h
    have : (univ.filter fun l => f l = some e) = {l} := by
      ext l'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => hinj _ _ h hl, fun h => h ▸ hl⟩
    rw [this, sum_singleton]
    exact hu l hl
  · push Not at h
    rw [filter_false_of_mem fun l _ => h l, sum_empty]
    exact hB

/-- **All labels of a set occur** with probability at most the product of their rates, even if
infinitely many labels are possible. -/
theorem IsLocalStochastic.sum_forall_mem_label_le {w : Finset Loc → ℝ} {p : Loc → ℝ}
    (h : IsLocalStochastic w p) (f : Loc → Option E) (A : Finset E) :
    ∑ Φ with ∀ e ∈ A, ∃ l ∈ Φ, f l = some e, w Φ ≤ ∏ e ∈ A, linkRate f p e := by
  refine h.sum_le_prod_of_disjoint_witness A
    (fun e => (univ.filter fun l => f l = some e).image fun l => {l}) _ ?_ |>.trans_eq ?_
  · intro Φ hΦ
    rcases A.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · exact ⟨fun _ => ∅, by simp, by simp⟩
    have : Nonempty Loc := ⟨(hΦ e₀ he₀).choose⟩
    choose! g hg using hΦ
    refine ⟨fun e => {g e}, fun e he => ⟨mem_image.2 ⟨g e, ?_, rfl⟩, ?_⟩, ?_⟩
    · simpa using (hg e he).2
    · simpa using (hg e he).1
    · intro e he e' he' hne
      rw [disjoint_singleton]
      intro heq
      have h1 := (hg e he).2
      rw [heq, (hg e' he').2] at h1
      exact hne (Option.some_injective _ h1).symm
  · refine prod_congr rfl fun e _ => ?_
    rw [sum_image fun _ _ _ _ hxy => singleton_injective hxy]
    simp [linkRate]

omit [DecidableEq Loc] in
/-- **The rate of a label in two stages.** Let `f` assign an intermediate label to every location,
and let `g` assign the final label to the intermediate one. If the intermediate labels with final
label `e` and nonzero rate are injectively named by the elements of `K`, then the rate of `e` is at
most the sum of bounds for the named rates. -/
theorem linkRate_bind_le {F κ : Type*} [DecidableEq F] {f : Loc → Option F} {g : F → Option E}
    {p : Loc → ℝ} (hp : ∀ l, 0 ≤ p l) {e : E} (φ : F → κ) (K : Finset κ) (B : κ → ℝ)
    (hB : ∀ k ∈ K, 0 ≤ B k) (hinj : ∀ w w', g w = some e → g w' = some e → φ w = φ w' → w = w')
    (h : ∀ w, g w = some e → linkRate f p w ≤ 0 ∨ φ w ∈ K ∧ linkRate f p w ≤ B (φ w)) :
    linkRate (fun l => (f l).bind g) p e ≤ ∑ k ∈ K, B k := by
  classical
  have hsub : linkRate (fun l => (f l).bind g) p e ≤ ∑ k ∈ K, ∑ l with
      (∃ w, f l = some w ∧ g w = some e ∧ φ w = k), p l := by
    unfold linkRate
    rw [← sum_filter_add_sum_filter_not _ fun l => ∃ w, f l = some w ∧ φ w ∈ K, filter_filter,
      filter_filter]
    have hz : ∑ l with (f l).bind g = some e ∧ ¬ ∃ w, f l = some w ∧ φ w ∈ K, p l ≤ 0 := by
      refine sum_nonpos fun l hl => ?_
      obtain ⟨h1, h2⟩ := (mem_filter.1 hl).2
      obtain ⟨w, hw, hg⟩ := Option.bind_eq_some_iff.1 h1
      rcases h w hg with h0 | h0
      · exact (single_le_sum (f := p) (fun l _ => hp l)
          (mem_filter.2 ⟨mem_univ l, hw⟩)).trans h0
      · exact (h2 ⟨w, hw, h0.1⟩).elim
    refine (add_le_of_nonpos_right hz).trans (le_of_eq ?_)
    rw [← sum_biUnion]
    · refine sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨⟨w, hw, hg⟩, w', hw', hk⟩
        obtain rfl : w = w' := Option.some_injective _ (hw.symm.trans hw')
        exact ⟨_, hk, w, hw, hg, rfl⟩
      · rintro ⟨_, hk, w, hw, hg, rfl⟩
        exact ⟨⟨w, hw, hg⟩, w, hw, hk⟩
    · refine fun k _ k' _ hne => disjoint_left.2 fun l hl hl' => hne ?_
      obtain ⟨w, hw, -, rfl⟩ := (mem_filter.1 hl).2
      obtain ⟨w', hw', -, rfl⟩ := (mem_filter.1 hl').2
      rw [Option.some_injective _ (hw.symm.trans hw')]
  refine hsub.trans (sum_le_sum fun k hk => ?_)
  by_cases hex : ∃ w, g w = some e ∧ φ w = k
  · obtain ⟨w, hg, rfl⟩ := hex
    have : ∑ l with (∃ w', f l = some w' ∧ g w' = some e ∧ φ w' = φ w), p l = linkRate f p w := by
      unfold linkRate
      refine sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨w', hf, hg', hφ⟩ => hinj _ _ hg' hg hφ ▸ hf, fun hf => ⟨w, hf, hg, rfl⟩⟩
    rw [this]
    rcases h w hg with h0 | h0
    · exact h0.trans (hB _ hk)
    · exact h0.2
  · refine le_of_eq_of_le (sum_eq_zero fun l hl => ?_) (hB k hk)
    obtain ⟨w, -, hg, hφ⟩ := (mem_filter.1 hl).2
    exact (hex ⟨w, hg, hφ⟩).elim

section LabelSet

variable [Fintype E]

/-- The labels that occur in the fault path `Φ`. -/
def labelSet (f : Loc → Option E) (Φ : Finset Loc) : Finset E :=
  univ.filter fun e => ∃ l ∈ Φ, f l = some e

omit [Fintype Loc] [DecidableEq Loc] in
@[simp] theorem mem_labelSet {f : Loc → Option E} {Φ : Finset Loc} {e : E} :
    e ∈ labelSet f Φ ↔ ∃ l ∈ Φ, f l = some e := by
  simp [labelSet]

/-- The distribution of the set of labels that occur. -/
noncomputable def pushWeight (f : Loc → Option E) (w : Finset Loc → ℝ) (Ψ : Finset E) : ℝ :=
  ∑ Φ with labelSet f Φ = Ψ, w Φ

omit [DecidableEq Loc] in
/-- Sums over a property of the label set are sums over fault paths. -/
theorem sum_pushWeight (f : Loc → Option E) (w : Finset Loc → ℝ) (P : Finset E → Prop)
    [DecidablePred P] :
    ∑ Ψ with P Ψ, pushWeight f w Ψ = ∑ Φ with P (labelSet f Φ), w Φ := by
  unfold pushWeight
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => P (labelSet f Φ))
    (t := univ.filter P) (g := labelSet f) (f := w)
    (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ψ hΨ => sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.1 hΨ).2, h⟩, fun h => h.2⟩

/-- **Pushed-forward noise is local stochastic**, and the rate of a label is the sum of the rates
of its locations. -/
theorem IsLocalStochastic.pushWeight {w : Finset Loc → ℝ} {p : Loc → ℝ}
    (h : IsLocalStochastic w p) (f : Loc → Option E) :
    IsLocalStochastic (_root_.pushWeight f w) (linkRate f p) where
  nonneg Ψ := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := by
    have := sum_pushWeight f w fun _ => True
    simpa [h.sum_eq_one] using this
  sum_superset_le A := by
    rw [sum_pushWeight]
    refine le_of_eq_of_le (sum_congr ?_ fun _ _ => rfl) (h.sum_forall_mem_label_le f A)
    ext Φ
    simp only [mem_filter, mem_univ, true_and, subset_iff, mem_labelSet]

end LabelSet
