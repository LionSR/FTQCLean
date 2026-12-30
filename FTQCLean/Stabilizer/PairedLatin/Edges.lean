/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Insert
import Mathlib.Data.Fin.VecNotation

/-!
# Edge lists and the equal-cardinality covering argument

A double supplies one edge and a triangle supplies three.
Certifying that each required edge is supplied at least once is
enough when the counts agree. Use the same argument for labels.
-/

open Function Finset

namespace Symp.Checks.PairedLatin

variable {V E F D T : Type*}

/-- When every required object occurs and the counts agree,
the witnesses form a bijection. -/
theorem cover_equiv [Fintype E] [Fintype F] {U : Type*} {r : E → U} {s : F → U}
    (hr : Injective r) (he : Fintype.card E = Fintype.card F)
    (h : ∀ i, ∃ j, s j = r i) : ∃ f : E ≃ F, ∀ i, s (f i) = r i := by
  choose g hg using h
  have hi : Injective g := fun x y hx => hr ((hg x).symm.trans ((congrArg s hx).trans (hg y)))
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi, he⟩), hg⟩

theorem injective_of_cover [Fintype E] [Fintype F] {r : E → V} {s : F → V}
    (hr : Injective r) (he : Fintype.card E = Fintype.card F)
    (h : ∀ i, ∃ j, s j = r i) : Injective s := by
  obtain ⟨f, hf⟩ := cover_equiv hr he h
  intro x y hxy
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨y, rfl⟩ := f.surjective y
  exact congrArg f (hr ((hf x).symm.trans (hxy.trans (hf y))))

/-- A triple with three named positions. In a two-leaf star
the first position is its center. -/
abbrev Trio (V : Type*) := V × V × V

/-- In the order of the two binary syndrome columns and their sum. -/
def sides (t : Trio V) : Fin 3 → V × V :=
  ![(t.1, t.2.2), (t.2.1, t.2.2), (t.1, t.2.1)]

def supplied (d : D → V × V) (t : T → Trio V) : D ⊕ T × Fin 3 → V × V :=
  Sum.elim d fun e => sides (t e.1) e.2

/-- A center and one specified leaf. -/
def ray (t : Trio V) (b : Bool) := (t.1, if b then t.2.2 else t.2.1)

variable [DecidableEq V]

def ends (e : V × V) : Finset V := {e.1, e.2}

theorem ends_eq {x y z w : V} :
    ends (x, y) = ends (z, w) ↔ (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  simp only [ends, ← coe_inj, coe_insert, coe_singleton, Set.pair_eq_pair_iff]

theorem ends_size {e : V × V} (h : e.1 ≠ e.2) : #(ends e) = 2 := card_pair h

theorem distinct_sides {t : Trio V} (h : ∀ i, #(ends (sides t i)) = 2) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  have h₀ : #(ends (t.1, t.2.2)) = 2 := h 0
  have h₁ : #(ends (t.2.1, t.2.2)) = 2 := h 1
  have h₂ : #(ends (t.1, t.2.1)) = 2 := h 2
  constructor
  · intro he
    simp [ends, he] at h₂
  constructor
  · intro he
    simp [ends, he] at h₀
  intro he
  simp [ends, he] at h₁

end Symp.Checks.PairedLatin
