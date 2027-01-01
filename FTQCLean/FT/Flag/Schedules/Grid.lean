/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.ShorEC
import FTQCLean.FT.Flag.Codes.CSS

/-!
# Flag distinguishability from geometry

On a CSS code whose qubits carry a row and a column, suppose that every `X`-type logical operator
meets at least `N` rows and every `Z`-type logical operator meets at least `N` columns (as for the
rotated surface code of distance `N`). If the flagged errors of each generator `j` are supported
on a set `R j` of qubits spanning at most two rows and at most two columns, then two errors
compatible with the same flag events and a budget of `t` faults differ by an operator supported
on at most `2 t` rows and `2 t` columns: each flag event contributes the two rows of its set, and
each fault not spent on a flag at most one row of a residual error. When `2 t < N` that operator
cannot be a logical operator, so the flagged errors are distinguishable
(`flagDistinguishable_of_grid`), for every number `t` of faults.
-/

open Finset

namespace PauliFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : Type*} [DecidableEq α] [DecidableEq β]
  {Λ : Type*}

/-- The qubits of the sets `R j` of the generators of a list of flag events. -/
def eventQubits (R : ℕ → Finset ι) : List (ℕ × Λ) → Finset ι
  | [] => ∅
  | p :: L => R p.1 ∪ eventQubits R L

omit [Fintype ι] in
theorem card_image_eventQubits_le {γ : Type*} [DecidableEq γ] (f : ι → γ) (R : ℕ → Finset ι)
    (hR : ∀ j, ((R j).image f).card ≤ 2) :
    ∀ L : List (ℕ × Λ), ((eventQubits R L).image f).card ≤ 2 * L.length
  | [] => by simp [eventQubits]
  | p :: L => by
    rw [eventQubits, Finset.image_union, List.length_cons]
    have := card_image_eventQubits_le f R hR L
    have := hR p.1
    have := Finset.card_union_le ((R p.1).image f) ((eventQubits R L).image f)
    omega

/-- An error compatible with flag events is, up to a residual error of weight at most the faults
not spent on flags, supported on the qubits of the flag events. -/
theorem exists_residual_of_mem_flagErr {H : ℕ → Λ → ℕ → Set (Symp ι F2)} {R : ℕ → Finset ι}
    (hH : ∀ j c v, ∀ h ∈ H j c v, Symp.support h ⊆ R j) :
    ∀ (L : List (ℕ × Λ)) {b : ℕ} {x : Symp ι F2}, x ∈ FlagErr H L b →
      ∃ g : Symp ι F2, Symp.weight g + L.length ≤ b ∧
        Symp.support (x + g) ⊆ eventQubits R L
  | [], _, x, hx => ⟨x, by rw [List.length_nil, add_zero]; exact hx, by simp [ZModModule.add_self]⟩
  | p :: L, b, _, ⟨v, h, y, hv, hvb, hh, hy, hx⟩ => by
    obtain ⟨g, hg, hs⟩ := exists_residual_of_mem_flagErr hH L hy
    refine ⟨g, by rw [List.length_cons]; omega, ?_⟩
    rw [hx, eventQubits, add_assoc]
    exact (Symp.support_add_subset _ _).trans (Finset.union_subset_union (hH _ _ _ h hh) hs)

omit [DecidableEq ι] in
/-- The rows (or columns) met by the support of a vector are at most its weight. -/
theorem card_image_support_le {γ : Type*} [DecidableEq γ] (f : ι → γ) (g : Symp ι F2) :
    ((Symp.support g).image f).card ≤ Symp.weight g :=
  Finset.card_image_le

/-- The rows (or columns) met by the qubits of the flag events and two residual errors. -/
theorem card_image_residual_le {γ : Type*} [DecidableEq γ] (f : ι → γ) (R : ℕ → Finset ι)
    (hf : ∀ j, ((R j).image f).card ≤ 2) (L : List (ℕ × Λ)) {t : ℕ} {gx gy : Symp ι F2}
    (hgx : Symp.weight gx + L.length ≤ t) (hgy : Symp.weight gy + L.length ≤ t) :
    ((eventQubits R L ∪ Symp.support gx ∪ Symp.support gy).image f).card ≤ 2 * t := by
  rw [Finset.image_union, Finset.image_union]
  have h1 := card_image_eventQubits_le f R hf L
  have h2 := card_image_support_le f gx
  have h3 := card_image_support_le f gy
  have h4 := Finset.card_union_le ((eventQubits R L).image f ∪ (Symp.support gx).image f)
    ((Symp.support gy).image f)
  have h5 := Finset.card_union_le ((eventQubits R L).image f) ((Symp.support gx).image f)
  omega

omit [DecidableEq ι] in
/-- **Flag distinguishability from geometry.** -/
theorem flagDistinguishable_of_grid {V : Submodule F2 (Symp ι F2)} (hS : Symp.IsCSS V)
    (row : ι → α) (col : ι → β) {N t : ℕ} (hN : 2 * t < N)
    (hX : ∀ u : ι → F2, Symp.mk u 0 ∈ Symp.dual V →
      ((univ.filter fun i => u i ≠ 0).image row).card < N → Symp.mk u 0 ∈ V)
    (hZ : ∀ u : ι → F2, Symp.mk 0 u ∈ Symp.dual V →
      ((univ.filter fun i => u i ≠ 0).image col).card < N → Symp.mk 0 u ∈ V)
    {H : ℕ → Λ → ℕ → Set (Symp ι F2)} (R : ℕ → Finset ι)
    (hH : ∀ j c v, ∀ h ∈ H j c v, Symp.support h ⊆ R j)
    (hRrow : ∀ j, ((R j).image row).card ≤ 2) (hRcol : ∀ j, ((R j).image col).card ≤ 2) :
    FlagDistinguishable V H t := by
  classical
  intro L x y hx hy hxy
  obtain ⟨gx, hgx, hsx⟩ := exists_residual_of_mem_flagErr hH L hx
  obtain ⟨gy, hgy, hsy⟩ := exists_residual_of_mem_flagErr hH L hy
  set T := eventQubits R L ∪ Symp.support gx ∪ Symp.support gy with hT
  have hsupp : Symp.support (x + y) ⊆ T := by
    have hxy' : x + y = (x + gx) + (y + gy) + gx + gy := by f2_abel
    rw [hxy']
    refine (Symp.support_add_subset _ _).trans (Finset.union_subset_union ?_ le_rfl)
    refine (Symp.support_add_subset _ _).trans (Finset.union_subset_union ?_ le_rfl)
    exact (Symp.support_add_subset _ _).trans (Finset.union_subset hsx hsy)
  obtain ⟨hdx, hdz⟩ := (hS.dual.mem_iff _).1 hxy
  refine (hS.mem_iff _).2 ⟨hX _ hdx ?_, hZ _ hdz ?_⟩
  · refine lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image fun i hi => ?_))
      (lt_of_le_of_lt (card_image_residual_le row R hRrow L hgx hgy) hN)
    exact hsupp (Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hi).2))
  · refine lt_of_le_of_lt (Finset.card_le_card (Finset.image_subset_image fun i hi => ?_))
      (lt_of_le_of_lt (card_image_residual_le col R hRcol L hgx hgy) hN)
    exact hsupp (Symp.mem_support.2 (Or.inr (Finset.mem_filter.1 hi).2))

end PauliFrame
