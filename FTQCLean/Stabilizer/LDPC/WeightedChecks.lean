/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Palette

/-!
# Shortening a check array with site costs

Only the containment of short undetected errors in the row span matters for the
counting argument. The rows need neither be independent nor pairwise orthogonal.
We retain the same ambient qubit type, restricting the test for short errors to
the sites that remain active.
-/

open Finset Submodule

namespace CheckWeight

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w l : ℕ}

theorem support_atSite {a : Letter} (ha : a ≠ 0) (i : ι) :
    Symp.support (atSite i a) = {i} := by
  ext j
  rw [← letter_ne_iff, mem_singleton]
  by_cases h : j = i
  · simp [h, ha]
  · simp [letter_atSite_of_ne h, h]

/-- Clear both binary components on the sites to be removed. -/
def cut (D : Finset ι) : Symp ι F2 →ₗ[F2] Symp ι F2 :=
  Symp.restrict (D : Set ι)ᶜ

theorem support_cut (D : Finset ι) (v : Symp ι F2) :
    Symp.support (cut D v) = Symp.support v \ D := by
  ext i
  by_cases hi : i ∈ D <;> simp [cut, hi]

theorem cut_eq_zero {D : Finset ι} {v : Symp ι F2} (h : Symp.support v ⊆ D) :
    cut D v = 0 := by
  rw [← Symp.support_eq_empty, support_cut, sdiff_eq_empty_iff_subset]
  exact h

theorem cut_eq_self {A D : Finset ι} {v : Symp ι F2} (h : Symp.support v ⊆ A \ D) :
    cut D v = v :=
  Symp.restrict_eq_self_iff.2 (Symp.mem_supported_iff.2 fun _ hi => (mem_sdiff.1 (h hi)).2)

theorem form_cut {A D : Finset ι} {v : Symp ι F2} (h : Symp.support v ⊆ A \ D)
    (u : Symp ι F2) : Symp.form (cut D u) v = Symp.form u v :=
  (Symp.form_restrict_left _ _ _).trans (congrArg (Symp.form u) (cut_eq_self h))

/-- A weighted test for short logical operators with a row weight bound.
The budget is inclusive. -/
structure WeightedChecks (ι : Type*) [Fintype ι] [DecidableEq ι] (w l : ℕ) where
  Row : Type
  [rows : Fintype Row]
  active : Finset ι
  g : Row → Symp ι F2
  cost : ι → ℕ
  weight : ∀ j, Symp.weight (g j) ≤ w
  detects : ∀ v, Symp.support v ⊆ active → ∑ i ∈ Symp.support v, cost i ≤ l →
    syndrome g v = 0 → v ∈ span F2 (Set.range g)

attribute [instance] WeightedChecks.rows

namespace WeightedChecks

variable (C : WeightedChecks ι w l)

/-- Number of active sites. -/
def n : ℕ := C.active.card

/-- Number of remaining rows. -/
def r : ℕ := Fintype.card C.Row

/-- Upper bound on total site cost, retaining even the inactive sites. -/
def total : ℕ := ∑ i, C.cost i

/-- Sites where an error can still be used in the sparse-column argument. -/
def low (T : ℕ) : Finset ι := C.active.filter fun i => C.cost i ≤ T

/-- Affordable sites at which some Pauli flips a single check. -/
def singletons (T : ℕ) : Finset ι := (C.low T).filter fun i => (units C.g i).Nonempty

/-- Removing equal numbers of rows and sites preserves the designed dimension. -/
structure Shortens (C' : WeightedChecks ι w l) : Prop where
  sites : C'.n ≤ C.n
  balance : C'.r + C.n = C.r + C'.n
  colors : tricolored C'.g ⊆ tricolored C.g

variable {C} {C' C'' : WeightedChecks ι w l}

theorem Shortens.rows_le (h : C.Shortens C') : C'.r ≤ C.r := by
  have := h.sites
  have := h.balance
  omega

theorem Shortens.trans (h : C.Shortens C') (h' : C'.Shortens C'') : C.Shortens C'' :=
  ⟨h'.sites.trans h.sites, by have := h.balance; have := h'.balance; omega,
    h'.colors.trans h.colors⟩

variable (C)

/-- The rows remaining after deleting J and clearing the sites D. -/
def rest (J : Finset C.Row) (D : Finset ι) (j : {k // k ∉ J}) : Symp ι F2 :=
  cut D (C.g j)

theorem rest_mem {J : Finset C.Row} {D : Finset ι} {j : C.Row} (hj : j ∉ J) :
    cut D (C.g j) ∈ span F2 (Set.range (C.rest J D)) :=
  subset_span (Set.mem_range_self (f := C.rest J D) ⟨j, hj⟩)

theorem syndrome_rest {J : Finset C.Row} {D : Finset ι} {v : Symp ι F2}
    (hv : Symp.support v ⊆ C.active \ D) (hz : syndrome (C.rest J D) v = 0)
    {j : C.Row} (hj : j ∉ J) : syndrome C.g v j = 0 := by
  rw [syndrome_apply, ← form_cut hv]
  exact congrFun hz ⟨j, hj⟩

/-- It suffices to give the new cost function and prove the detection property
on the surviving rows and sites. -/
theorem shorten {J : Finset C.Row} {D : Finset ι} (hD : D ⊆ C.active)
    (hcard : D.card = J.card) (c : ι → ℕ)
    (hd : ∀ v, Symp.support v ⊆ C.active \ D → ∑ i ∈ Symp.support v, c i ≤ l →
      syndrome (C.rest J D) v = 0 → v ∈ span F2 (Set.range (C.rest J D))) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.n + D.card = C.n ∧ B.total = ∑ i, c i := by
  classical
  let B : WeightedChecks ι w l :=
    { Row := {k // k ∉ J}
      active := C.active \ D
      g := C.rest J D
      cost := c
      weight := fun j => by
        rw [Symp.weight, rest, support_cut]
        exact (card_le_card sdiff_subset).trans (C.weight j)
      detects := hd }
  have hn : B.n + D.card = C.n := card_sdiff_add_card_eq_card hD
  have hr : B.r + D.card = C.r := by
    change Fintype.card {k // k ∉ J} + D.card = Fintype.card C.Row
    rw [hcard, Fintype.card_subtype_compl (· ∈ J), Fintype.card_coe,
      Nat.sub_add_cancel (card_le_univ _)]
  refine ⟨B, ⟨by omega, by omega, ?_⟩, hn, rfl⟩
  apply tricolored_mono
  intro i j h
  change letter i (cut D (C.g j.val)) ≠ 0 at h
  have hi := (letter_ne_iff _ _).1 h
  rw [support_cut] at hi
  refine ⟨j.val, ?_⟩
  change letter i (C.g j.val) = letter i (cut D (C.g j.val))
  have hm := (mem_sdiff.1 hi).2
  change (_, _) = (cut D (C.g j.val) (Sum.inl i), cut D (C.g j.val) (Sum.inr i))
  simp [cut, hm]

end WeightedChecks

end CheckWeight
