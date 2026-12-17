/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Natarajan dimension

The Natarajan dimension is the multiclass analogue of the VC dimension.  A hypothesis class
`H` of functions `X → Y` *N-shatters* a finite set `S ⊆ X` if there are two labellings
`f₀ f₁ : X → Y`, disagreeing everywhere on `S`, such that every way of choosing between `f₀`
and `f₁` pointwise on `S` is realised by some `h ∈ H`.

## Main results

* `NShatters.mono`, `NShatters.subset`: monotonicity in the class and the set.
* `nshatters_bool_iff`: for binary labels, N-shattering is ordinary (VC) shattering.
* `nshatters_univ`: the class of all functions N-shatters every set once `Y` has two labels.
* `NShatters.two_pow_le_card`: a finite class N-shattering `S` has at least `2 ^ |S|` members.
* `natDim` and `two_pow_natDim_le`: for finite `X`, `2 ^ natDim H ≤ |H|`, i.e.
  `natDim H ≤ log₂ |H|`.
-/

open Finset

namespace Natarajan

variable {X Y : Type*}

/-- `H` N-shatters `S`: two everywhere-different witnesses `f₀, f₁` on `S` and, for every
`T ⊆ S`, some `h ∈ H` agreeing with `f₀` on `T` and with `f₁` on `S \ T`. -/
def NShatters (H : Set (X → Y)) (S : Finset X) : Prop :=
  ∃ f₀ f₁ : X → Y, (∀ x ∈ S, f₀ x ≠ f₁ x) ∧
    ∀ T ⊆ S, ∃ h ∈ H, (∀ x ∈ T, h x = f₀ x) ∧ ∀ x ∈ S, x ∉ T → h x = f₁ x

/-- A larger class N-shatters everything a smaller one does. -/
theorem NShatters.mono {H H' : Set (X → Y)} (hH : H ⊆ H') {S : Finset X}
    (h : NShatters H S) : NShatters H' S := by
  obtain ⟨f₀, f₁, hne, hT⟩ := h
  refine ⟨f₀, f₁, hne, fun T hTS => ?_⟩
  obtain ⟨g, hg, h0, h1⟩ := hT T hTS
  exact ⟨g, hH hg, h0, h1⟩

/-- N-shattering passes to subsets. -/
theorem NShatters.subset {H : Set (X → Y)} {S S' : Finset X} (hS : S' ⊆ S)
    (h : NShatters H S) : NShatters H S' := by
  obtain ⟨f₀, f₁, hne, hT⟩ := h
  refine ⟨f₀, f₁, fun x hx => hne x (hS hx), fun T hTS => ?_⟩
  obtain ⟨g, hg, h0, h1⟩ := hT T (hTS.trans hS)
  exact ⟨g, hg, h0, fun x hx hxT => h1 x (hS hx) hxT⟩

/-- The empty set is N-shattered by every nonempty class. -/
theorem nshatters_empty {H : Set (X → Y)} (hH : H.Nonempty) [Inhabited Y] :
    NShatters H (∅ : Finset X) := by
  obtain ⟨g, hg⟩ := hH
  refine ⟨fun _ => default, fun _ => default, by simp, fun T _ => ⟨g, hg, ?_, by simp⟩⟩
  intro x hx
  exact absurd hx (by simp_all)

/-- **Binary case.**  For `Y = Bool`, N-shattering is exactly VC shattering. -/
theorem nshatters_bool_iff {H : Set (X → Bool)} {S : Finset X} :
    NShatters H S ↔ ∀ T ⊆ S, ∃ h ∈ H, ∀ x ∈ S, (h x = true ↔ x ∈ T) := by
  classical
  constructor
  · rintro ⟨f₀, f₁, hne, hT⟩ T hTS
    obtain ⟨g, hg, h0, h1⟩ :=
      hT (S.filter fun x => (f₀ x = true ↔ x ∈ T)) (filter_subset _ _)
    refine ⟨g, hg, fun x hx => ?_⟩
    by_cases hc : (f₀ x = true ↔ x ∈ T)
    · rw [h0 x (mem_filter.2 ⟨hx, hc⟩)]
      exact hc
    · have hx1 := h1 x hx (fun hm => hc (mem_filter.1 hm).2)
      have hn := hne x hx
      rw [hx1]
      cases h₀ : f₀ x <;> cases h₁ : f₁ x <;> simp_all
  · intro hT
    refine ⟨fun _ => true, fun _ => false, by simp, fun T hTS => ?_⟩
    obtain ⟨g, hg, hgT⟩ := hT T hTS
    refine ⟨g, hg, fun x hx => (hgT x (hTS hx)).2 hx, fun x hx hxT => ?_⟩
    simpa [hxT] using hgT x hx

/-- With two distinct labels, the class of all functions N-shatters every finite set. -/
theorem nshatters_univ {a b : Y} (hab : a ≠ b) (S : Finset X) :
    NShatters (Set.univ : Set (X → Y)) S := by
  classical
  refine ⟨fun _ => a, fun _ => b, fun _ _ => hab, fun T _ => ?_⟩
  refine ⟨fun x => if x ∈ T then a else b, Set.mem_univ _, fun x hx => by simp [hx],
    fun x _ hxT => by simp [hxT]⟩

/-- **Counting.**  A finite class that N-shatters `S` has at least `2 ^ |S|` members:
distinct subsets `T ⊆ S` are realised by distinct hypotheses. -/
theorem NShatters.two_pow_le_card {H : Finset (X → Y)} {S : Finset X}
    (h : NShatters (H : Set (X → Y)) S) : 2 ^ S.card ≤ H.card := by
  classical
  obtain ⟨f₀, f₁, hne, hT⟩ := h
  choose g hg h0 h1 using hT
  let G : Finset X → X → Y := fun T => if h : T ⊆ S then g T h else f₀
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
  constructor
  · intro hx
    by_contra hx'
    have e1 := h0 T hT x hx
    have e2 := h1 T' hT' x (hT hx) hx'
    rw [he'] at e1
    exact hne x (hT hx) (e1.symm.trans e2)
  · intro hx
    by_contra hx'
    have e1 := h0 T' hT' x hx
    have e2 := h1 T hT x (hT' hx) hx'
    rw [he'] at e2
    exact hne x (hT' hx) (e1.symm.trans e2)

section Dim

variable [Fintype X]

open Classical in
/-- The Natarajan dimension of a class on a finite domain: the largest size of an
N-shattered set. -/
noncomputable def natDim (H : Set (X → Y)) : ℕ :=
  (univ.filter fun S : Finset X => NShatters H S).sup card

theorem card_le_natDim {H : Set (X → Y)} {S : Finset X} (h : NShatters H S) :
    S.card ≤ natDim H := by
  classical
  unfold natDim
  exact le_sup (f := card) (mem_filter.2 ⟨mem_univ _, h⟩)

theorem natDim_le_card_univ (H : Set (X → Y)) : natDim H ≤ Fintype.card X := by
  classical
  unfold natDim
  exact Finset.sup_le fun S _ => card_le_univ S

/-- The Natarajan dimension is monotone in the class. -/
theorem natDim_mono {H H' : Set (X → Y)} (hH : H ⊆ H') : natDim H ≤ natDim H' := by
  classical
  unfold natDim
  refine Finset.sup_le fun S hS => ?_
  exact card_le_natDim ((mem_filter.1 hS).2.mono hH)

/-- An N-shattered set of maximal size exists (given a nonempty class and inhabited labels). -/
theorem exists_nshatters_natDim {H : Set (X → Y)} (hH : H.Nonempty) [Inhabited Y] :
    ∃ S : Finset X, NShatters H S ∧ S.card = natDim H := by
  classical
  have hne : (univ.filter fun S : Finset X => NShatters H S).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, nshatters_empty hH⟩⟩
  obtain ⟨S, hS, he⟩ := exists_mem_eq_sup _ hne card
  refine ⟨S, (mem_filter.1 hS).2, ?_⟩
  unfold natDim
  convert he.symm

/-- **`natDim H ≤ log₂ |H|`.** -/
theorem two_pow_natDim_le {H : Finset (X → Y)} (hH : H.Nonempty) [Inhabited Y] :
    2 ^ natDim (H : Set (X → Y)) ≤ H.card := by
  obtain ⟨S, hS, he⟩ := exists_nshatters_natDim (H := (H : Set (X → Y))) hH
  rw [← he]
  exact hS.two_pow_le_card

/-- With two distinct labels the class of all functions has full Natarajan dimension. -/
theorem natDim_univ {a b : Y} (hab : a ≠ b) :
    natDim (Set.univ : Set (X → Y)) = Fintype.card X :=
  le_antisymm (natDim_le_card_univ _) (card_le_natDim (S := univ) (nshatters_univ hab _))

end Dim

end Natarajan
