/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SATPreprocessing
import Mathlib.Data.Finset.Prod

/-!
# Davis–Putnam variable elimination

Eliminating a variable `x` from a CNF formula `F` replaces all clauses mentioning `x` by
their pairwise resolvents on `x`:
`elim F x = {C ∈ F : x ∉ C} ∪ {(C ∖ x) ∪ (D ∖ ¬x) : x ∈ C ∈ F, ¬x ∈ D ∈ F}`.

* `DavisPutnam.satF_elim`: every model of `F` is a model of `elim F x`.
* `DavisPutnam.sat_of_elim`: every model of `elim F x` extends, by changing only the value
  of `x`, to a model of `F`.
* `DavisPutnam.sat_iff_elim` (**Davis–Putnam**): `F` is satisfiable iff `elim F x` is.
* `DavisPutnam.card_elim_le`: `|elim F x| ≤ |F_rest| + |F_x| · |F_¬x|`, the quantity
  bounded variable elimination (SatELite) compares with `|F|`.

## References

* M. Davis, H. Putnam, *A computing procedure for quantification theory*, J. ACM 7 (1960),
  201–215.
* N. Eén, A. Biere, *Effective preprocessing in SAT through variable and clause
  elimination*, SAT 2005.
-/

namespace DavisPutnam

open Finset Resolution

variable {V : Type*} [DecidableEq V]

/-- The clauses containing the literal `(x, b)`. -/
def pos (F : Finset (Finset (V × Bool))) (x : V) (b : Bool) : Finset (Finset (V × Bool)) :=
  F.filter fun C => (x, b) ∈ C

/-- The clauses not mentioning `x`. -/
def rest (F : Finset (Finset (V × Bool))) (x : V) : Finset (Finset (V × Bool)) :=
  F.filter fun C => (x, true) ∉ C ∧ (x, false) ∉ C

/-- The resolvent of `C ∋ x` and `D ∋ ¬x` on `x`. -/
def res (x : V) (C D : Finset (V × Bool)) : Finset (V × Bool) :=
  C.erase (x, true) ∪ D.erase (x, false)

/-- Davis–Putnam elimination of `x`. -/
def elim (F : Finset (Finset (V × Bool))) (x : V) : Finset (Finset (V × Bool)) :=
  rest F x ∪ (pos F x true ×ˢ pos F x false).image fun p => res x p.1 p.2

/-- Changing `a` at `x` to `b` keeps every satisfied literal other than `(x, !b)` satisfied. -/
theorem upd {a : V → Bool} {x : V} {b : Bool} {ℓ : V × Bool} (hne : ℓ ≠ (x, !b))
    (h : a ℓ.1 = ℓ.2) : Function.update a x b ℓ.1 = ℓ.2 := by
  obtain ⟨y, c⟩ := ℓ
  by_cases hy : y = x
  · subst hy
    simp only [Function.update_self]
    cases b <;> cases c <;> simp_all
  · simpa [Function.update_of_ne hy] using h

/-- Every model of `F` is a model of `elim F x`. -/
theorem satF_elim {F : Finset (Finset (V × Bool))} {x : V} {a : V → Bool} (ha : SatF a F) :
    SatF a (elim F x) := by
  intro R hR
  rcases mem_union.1 hR with hR | hR
  · exact ha R (mem_filter.1 hR).1
  · obtain ⟨⟨C, D⟩, hCD, rfl⟩ := mem_image.1 hR
    obtain ⟨hC, hD⟩ := mem_product.1 hCD
    obtain ⟨ℓ, hℓ, hs⟩ := ha C (mem_filter.1 hC).1
    by_cases h1 : ℓ = (x, true)
    · subst h1
      obtain ⟨m, hm, hms⟩ := ha D (mem_filter.1 hD).1
      refine ⟨m, mem_union_right _ (mem_erase.2 ⟨?_, hm⟩), hms⟩
      rintro rfl
      simp_all
    · exact ⟨ℓ, mem_union_left _ (mem_erase.2 ⟨h1, hℓ⟩), hs⟩

/-- Every model of `elim F x` can be repaired at `x` into a model of `F`. -/
theorem sat_of_elim {F : Finset (Finset (V × Bool))} {x : V} {a : V → Bool}
    (ha : SatF a (elim F x)) : ∃ b, SatF (Function.update a x b) F := by
  by_cases hall : ∀ C ∈ pos F x true, SatC (Function.update a x false) C
  · refine ⟨false, fun C hC => ?_⟩
    by_cases hxt : (x, true) ∈ C
    · exact hall C (mem_filter.2 ⟨hC, hxt⟩)
    by_cases hxf : (x, false) ∈ C
    · exact ⟨(x, false), hxf, by simp⟩
    · obtain ⟨ℓ, hℓ, hs⟩ := ha C (mem_union_left _ (mem_filter.2 ⟨hC, hxt, hxf⟩))
      exact ⟨ℓ, hℓ, upd (fun h => hxt (by subst h; exact hℓ)) hs⟩
  · simp only [not_forall, exists_prop] at hall
    obtain ⟨C0, hC0, hns⟩ := hall
    refine ⟨true, fun D hD => ?_⟩
    by_cases hxt : (x, true) ∈ D
    · exact ⟨(x, true), hxt, by simp⟩
    by_cases hxf : (x, false) ∈ D
    · obtain ⟨ℓ, hℓ, hs⟩ := ha (res x C0 D) (mem_union_right _ (mem_image.2
        ⟨(C0, D), mem_product.2 ⟨hC0, mem_filter.2 ⟨hD, hxf⟩⟩, rfl⟩))
      rcases mem_union.1 hℓ with h | h
      · obtain ⟨hne, hℓC⟩ := mem_erase.1 h
        exact absurd ⟨ℓ, hℓC, upd (b := false) (by simpa using hne) hs⟩ hns
      · obtain ⟨hne, hℓD⟩ := mem_erase.1 h
        exact ⟨ℓ, hℓD, upd (by simpa using hne) hs⟩
    · obtain ⟨ℓ, hℓ, hs⟩ := ha D (mem_union_left _ (mem_filter.2 ⟨hD, hxt, hxf⟩))
      exact ⟨ℓ, hℓ, upd (fun h => hxf (by subst h; exact hℓ)) hs⟩

/-- **Davis–Putnam.** Eliminating a variable preserves satisfiability. -/
theorem sat_iff_elim (F : Finset (Finset (V × Bool))) (x : V) :
    (∃ a, SatF a F) ↔ ∃ a, SatF a (elim F x) :=
  ⟨fun ⟨a, ha⟩ => ⟨a, satF_elim ha⟩, fun ⟨_, ha⟩ =>
    let ⟨_, hb⟩ := sat_of_elim ha; ⟨_, hb⟩⟩

/-- Size of the eliminated formula. -/
theorem card_elim_le (F : Finset (Finset (V × Bool))) (x : V) :
    (elim F x).card ≤ (rest F x).card + (pos F x true).card * (pos F x false).card := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans (card_product _ _).le

/-- Every clause of `F` is in `rest`, `pos x true` or `pos x false`. -/
theorem card_le_split (F : Finset (Finset (V × Bool))) (x : V) :
    F.card ≤ (rest F x).card + (pos F x true).card + (pos F x false).card := by
  have : F ⊆ rest F x ∪ pos F x true ∪ pos F x false := by
    intro C hC
    simp only [mem_union, rest, pos, mem_filter]
    tauto
  exact (card_le_card this).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- If `x` is pure (occurs only positively), elimination just deletes its clauses. -/
theorem elim_of_pure {F : Finset (Finset (V × Bool))} {x : V} (h : pos F x false = ∅) :
    elim F x = rest F x := by
  simp [elim, h]

end DavisPutnam
