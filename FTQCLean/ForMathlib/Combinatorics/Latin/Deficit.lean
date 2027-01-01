/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.Regular

/-!
# A partial Latin filling missing each symbol once

New application of König's theorem. Suppose there are `h` symbols
and all degrees are `h` except for `h` vertices of degree `h-1`
on either side. Each symbol can be omitted once per side, with
a different symbol at each deficient vertex. We may label the
symbols by the deficient vertices on either one of the two sides.
-/

open Finset

namespace BipartiteEdgeColoring.PartialLatin

variable {L R C : Type*} [DecidableEq L] [DecidableEq R]

private def addMargins (P : Finset (L × R)) (X : Finset L) (Y : Finset R) :
    Option L × Option R → Prop
  | (some x, some y) => (x, y) ∈ P
  | (some x, none) => x ∈ X
  | (none, some y) => y ∈ Y
  | (none, none) => False

private noncomputable def padded [Fintype L] [Fintype R] (P : Finset (L × R))
    (X : Finset L) (Y : Finset R) := by
  classical
  exact univ.filter (addMargins P X Y)

variable [Fintype L] [Fintype R]

omit [DecidableEq R] in
private theorem padded_row (P : Finset (L × R)) (X : Finset L) (Y : Finset R)
    {h : ℕ} (hy : #Y = h) (ha : ∀ x, degL P x + (if x ∈ X then 1 else 0) = h) :
    ∀ x, degL (padded P X Y) x = h := by
  classical
  rintro (_ | x) <;> rw [degL_count, card_filter, Fintype.sum_option]
  · simp [padded, addMargins, hy]
  simpa [padded, addMargins, degL_count, add_comm] using ha x

omit [DecidableEq L] in
private theorem padded_col (P : Finset (L × R)) (X : Finset L) (Y : Finset R)
    {h : ℕ} (hx : #X = h) (hb : ∀ y, degR P y + (if y ∈ Y then 1 else 0) = h) :
    ∀ y, degR (padded P X Y) y = h := by
  classical
  rintro (_ | y) <;> rw [degR_count, card_filter, Fintype.sum_option]
  · simp [padded, addMargins, hx]
  simpa [padded, addMargins, degR_count, add_comm] using hb y

variable [Fintype C]

omit [DecidableEq L] in
private theorem margin_map (X : Finset L) (p : C → Option L → Prop)
    [∀ z, DecidablePred (p z)] (hx : #X = Fintype.card C)
    (hc : ∀ z, #(univ.filter (p z)) = 1)
    (hm : ∀ z x, p z x → ∃ i ∈ X, x = some i)
    (hi : ∀ z z' x, p z x → p z' x → z = z') :
    ∃ e : C ≃ ↥X, ∀ z x, p z (some x) ↔ x = (e z).val := by
  choose t ht using fun z => card_eq_one.mp (hc z)
  have he (z : C) (x : Option L) : p z x ↔ x = t z := by
    rw [← mem_singleton, ← ht]
    simp
  choose g hg hu using fun z => hm _ _ ((he z _).mpr rfl)
  let f : C → ↥X := fun z => ⟨g z, hg z⟩
  have hf : Function.Injective f := by
    intro z z' hh
    apply hi z z' (t z) ((he _ _).mpr rfl)
    rw [he, hu z, hu z']
    exact congrArg some (congrArg Subtype.val hh)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_coe, hx]⟩), fun z x => ?_⟩
  rw [he, hu, Option.some.injEq]
  rfl

omit [Fintype L] [Fintype R] in
/-- A filling with one missing row and column per symbol, bijectively
assigned to the degree deficits. -/
theorem deficit [Finite L] [Finite R] (C : Type*) [Fintype C] (P : Finset (L × R))
    (X : Finset L) (Y : Finset R)
    (hx : #X = Fintype.card C) (hy : #Y = Fintype.card C)
    (ha : ∀ x, degL P x + (if x ∈ X then 1 else 0) = Fintype.card C)
    (hb : ∀ y, degR P y + (if y ∈ Y then 1 else 0) = Fintype.card C) :
    ∃ (e : C ≃ ↥X) (d : C ≃ ↥Y),
      Nonempty (PartialLatin P (fun z => {(e z).val}) (fun z => {(d z).val})) := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite R
  obtain ⟨f⟩ := regular C _ (padded_row P X Y hy ha) (padded_col P X Y hx hb)
  obtain ⟨e, he⟩ := margin_map X (fun z x => (x, none) ∈ f.cells z) hx (by
    intro z
    simpa [degR_count] using f.col z none) (by
      intro z x hv
      have hh := f.subset _ hv
      cases x
      · simp [padded, addMargins] at hh
      simpa [padded, addMargins] using hh) (fun _ _ _ h h' => f.unique h h')
  obtain ⟨d, hd⟩ := margin_map Y (fun z y => (none, y) ∈ f.cells z) hy (by
    intro z
    simpa [degL_count] using f.row z none) (by
      intro z y hv
      have hh := f.subset _ hv
      cases y
      · simp [padded, addMargins] at hh
      simpa [padded, addMargins] using hh) (fun _ _ _ h h' => f.unique h h')
  let S := fun z => univ.filter fun a : L × R => (some a.1, some a.2) ∈ f.cells z
  refine ⟨e, d, ⟨S, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨x, y⟩
    simpa [padded, addMargins, S] using f.mem (some x, some y)
  · intro i z z' hz hz'
    exact f.unique (mem_filter.mp hz).2 (mem_filter.mp hz').2
  · intro z x
    have hh := f.row z (some x)
    rw [degL_count, card_filter, Fintype.sum_option] at hh
    simpa [degL_count, S, he, add_comm] using hh
  intro z y
  have hh := f.col z (some y)
  rw [degR_count, card_filter, Fintype.sum_option] at hh
  simpa [degR_count, S, hd, add_comm] using hh

end BipartiteEdgeColoring.PartialLatin
