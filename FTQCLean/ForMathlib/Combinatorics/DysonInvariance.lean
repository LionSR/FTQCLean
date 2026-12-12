/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Data.Int.Interval

/-!
# Invariance of the Dyson e-transform

The Dyson e-transform replaces `(s, t)` by `(s ∪ (e +ᵥ t), t ∩ (-e +ᵥ s))`. Mathlib's
`Mathlib.Combinatorics.Additive.ETransform` lists as TODO the invariance property: in `ℤ`,
for `0 ≤ e`, `t` contained in the nonnegative integers and `e ∈ s` whenever `0 ∈ t`, the quantity
`#(s ∩ [1, m]) + #(t ∩ [1, m - e])` is unchanged.

We prove a general version (`card_inter_add_card_inter`) for arbitrary windows `U`, `V` in an
additive commutative group, and deduce the integer statement (`card_Icc_invariant`).

## Main results

* `DysonInvariance.card_inter_add_card_inter`: the general invariance.
* `DysonInvariance.card_Icc_invariant`: the classical invariance on `ℤ`.
* `DysonInvariance.zero_mem_snd`: the transform keeps `0` in the second set when `e ∈ s`.
-/

open scoped Pointwise

namespace DysonInvariance

open Finset

variable {α : Type*} [AddCommGroup α] [DecidableEq α]

/-- **Invariance of the Dyson e-transform**, general form. If translation by `e` maps `t ∩ V`
into `U`, and every `x ∈ t` with `e + x ∈ U` lies in `V` unless `e + x ∈ s` already, then
`#(s ∩ U) + #(t ∩ V)` is invariant under the Dyson e-transform. -/
theorem card_inter_add_card_inter (e : α) (s t U V : Finset α)
    (hUV : ∀ x ∈ t, x ∈ V → e + x ∈ U)
    (hVU : ∀ x ∈ t, e + x ∈ U → e + x ∉ s → x ∈ V) :
    #((addDysonETransform e (s, t)).1 ∩ U) + #((addDysonETransform e (s, t)).2 ∩ V) =
      #(s ∩ U) + #(t ∩ V) := by
  simp only [addDysonETransform_fst, addDysonETransform_snd]
  set A := ((e +ᵥ t) ∩ U) \ s with hA
  set B := (t ∩ V) \ (-e +ᵥ s) with hB
  have h1 : (s ∪ (e +ᵥ t)) ∩ U = (s ∩ U) ∪ A := by
    ext y
    simp only [mem_inter, mem_union, hA, mem_sdiff]
    tauto
  have h1' : Disjoint (s ∩ U) A := by
    rw [disjoint_left]
    intro y hy hyA
    exact (mem_sdiff.1 hyA).2 (mem_inter.1 hy).1
  have h2 : t ∩ V = ((t ∩ (-e +ᵥ s)) ∩ V) ∪ B := by
    ext y
    simp only [mem_inter, mem_union, hB, mem_sdiff]
    tauto
  have h2' : Disjoint ((t ∩ (-e +ᵥ s)) ∩ V) B := by
    rw [disjoint_left]
    intro y hy hyB
    exact (mem_sdiff.1 hyB).2 (mem_inter.1 (mem_inter.1 hy).1).2
  have h3 : A = e +ᵥ B := by
    ext y
    simp only [hA, hB, mem_sdiff, mem_inter, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, hyU⟩, hys⟩
      refine ⟨x, ⟨⟨hx, hVU x hx hyU hys⟩, ?_⟩, rfl⟩
      rintro ⟨z, hz, hzx⟩
      apply hys
      rw [← hzx]
      simpa using hz
    · rintro ⟨x, ⟨⟨hx, hxV⟩, hxs⟩, rfl⟩
      refine ⟨⟨⟨x, hx, rfl⟩, hUV x hx hxV⟩, fun h => hxs ⟨e + x, h, neg_add_cancel_left e x⟩⟩
  have hc : #A = #B := by rw [h3, card_vadd_finset]
  rw [h1, card_union_of_disjoint h1', h2, card_union_of_disjoint h2', hc]
  omega

/-- **Invariance of the Dyson e-transform** on `ℤ`: for `0 ≤ e`, `t` contained in the
nonnegative integers, and `e ∈ s` whenever `0 ∈ t`, the quantity
`#(s ∩ [1, m]) + #(t ∩ [1, m - e])` is unchanged by the Dyson e-transform. -/
theorem card_Icc_invariant {e : ℤ} (he : 0 ≤ e) (s t : Finset ℤ) (ht : ∀ x ∈ t, 0 ≤ x)
    (h0 : 0 ∈ t → e ∈ s) (m : ℤ) :
    #((addDysonETransform e (s, t)).1 ∩ Icc 1 m) +
        #((addDysonETransform e (s, t)).2 ∩ Icc 1 (m - e)) =
      #(s ∩ Icc 1 m) + #(t ∩ Icc 1 (m - e)) := by
  apply card_inter_add_card_inter
  · intro x _ hx
    simp only [mem_Icc] at hx ⊢
    omega
  · intro x hx hxU hxs
    simp only [mem_Icc] at hxU ⊢
    refine ⟨?_, by omega⟩
    rcases (ht x hx).lt_or_eq with h | h
    · omega
    · subst h
      exact absurd (by simpa using h0 hx) hxs

/-- The second set of the Dyson e-transform contains `0` if `t` does and `e ∈ s`. -/
theorem zero_mem_snd {e : α} {s t : Finset α} (ht : 0 ∈ t) (hs : e ∈ s) :
    (0 : α) ∈ (addDysonETransform e (s, t)).2 := by
  simp only [addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
  exact ⟨ht, e, hs, neg_add_cancel e⟩

/-- The first set of the Dyson e-transform contains the first set. -/
theorem subset_fst (e : α) (s t : Finset α) : s ⊆ (addDysonETransform e (s, t)).1 :=
  subset_union_left

/-- The second set of the Dyson e-transform is contained in the second set. -/
theorem snd_subset (e : α) (s t : Finset α) : (addDysonETransform e (s, t)).2 ⊆ t :=
  inter_subset_left

end DysonInvariance
