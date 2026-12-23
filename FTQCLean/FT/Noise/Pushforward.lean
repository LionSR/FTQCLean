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
