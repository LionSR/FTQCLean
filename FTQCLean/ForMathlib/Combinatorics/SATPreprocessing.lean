/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DPLL

/-!
# Satisfiability-preserving simplification rules for CNF formulas

We work with the clause representation of `Resolution`. Each of the following rules turns a
formula `F` into a simpler formula that is satisfiable iff `F` is:

* `SATPre.sat_iff_unit` (**unit propagation**): if `{(x, b)}` is a clause of `F`, then `F` is
  satisfiable iff `F|_{x = b}` is; `SATPre.sat_iff_units` iterates this along a list of units.
* `SATPre.satF_erase_subsumed` (**subsumption**): if `C ⊆ D` are both clauses of `F`, then
  `F` and `F \ {D}` have the same models.
* `SATPre.satF_erase_taut` (**tautology elimination**): a clause containing both `(x, true)`
  and `(x, false)` can be dropped without changing the models.
* `SATPre.satF_union` / `SATPre.satF_restrict_of_eq`: basic algebra of models.

## References

* M. Davis, G. Logemann, D. Loveland, *A machine program for theorem-proving*,
  Commun. ACM 5 (1962), 394–397.
* N. Eén, A. Biere, *Effective preprocessing in SAT through variable and clause
  elimination*, SAT 2005.
-/

namespace SATPre

open Finset Resolution

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- A model satisfies every unit clause. -/
theorem eq_of_unit {F : Finset (Finset (V × Bool))} {x : V} {b : Bool} (h : {(x, b)} ∈ F)
    {a : V → Bool} (ha : SatF a F) : a x = b := by
  obtain ⟨ℓ, hℓ, hsat⟩ := ha _ h
  rw [mem_singleton] at hℓ
  subst hℓ
  exact hsat

/-- **Unit propagation** preserves satisfiability. -/
theorem sat_iff_unit {F : Finset (Finset (V × Bool))} {x : V} {b : Bool} (h : {(x, b)} ∈ F) :
    (∃ a, SatF a F) ↔ ∃ a, SatF a (restrict F x b) := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, eq_of_unit h ha ▸ DPLL.satF_restrict ha x⟩
  · rintro ⟨a, ha⟩
    by_contra hF
    exact unsat_restrict (not_exists.1 hF) x b a ha

/-- Propagate a list of literals in order. -/
def propagate : List (V × Bool) → Finset (Finset (V × Bool)) → Finset (Finset (V × Bool))
  | [], F => F
  | ℓ :: ls, F => propagate ls (restrict F ℓ.1 ℓ.2)

/-- A list of literals each of which is a unit clause at the moment it is propagated. -/
def UnitChain : List (V × Bool) → Finset (Finset (V × Bool)) → Prop
  | [], _ => True
  | ℓ :: ls, F => {ℓ} ∈ F ∧ UnitChain ls (restrict F ℓ.1 ℓ.2)

/-- Iterated unit propagation preserves satisfiability. -/
theorem sat_iff_units : ∀ (ls : List (V × Bool)) (F : Finset (Finset (V × Bool))),
    UnitChain ls F → ((∃ a, SatF a F) ↔ ∃ a, SatF a (propagate ls F))
  | [], _, _ => Iff.rfl
  | ℓ :: ls, F, ⟨h, hs⟩ => by
    rw [propagate, ← sat_iff_units ls _ hs]
    exact sat_iff_unit (x := ℓ.1) (b := ℓ.2) h

/-- If unit propagation produces the empty clause, the formula is unsatisfiable. -/
theorem unsat_of_units {ls : List (V × Bool)} {F : Finset (Finset (V × Bool))}
    (hs : UnitChain ls F) (h0 : ∅ ∈ propagate ls F) (a : V → Bool) : ¬ SatF a F := fun ha =>
  let ⟨a', ha'⟩ := (sat_iff_units ls F hs).1 ⟨a, ha⟩
  DPLL.unsat_of_empty h0 a' ha'

/-- Models of a union. -/
theorem satF_union {F G : Finset (Finset (V × Bool))} {a : V → Bool} :
    SatF a (F ∪ G) ↔ SatF a F ∧ SatF a G := by
  simp only [SatF, mem_union]
  exact ⟨fun h => ⟨fun C hC => h C (Or.inl hC), fun C hC => h C (Or.inr hC)⟩,
    fun h C hC => hC.elim (h.1 C) (h.2 C)⟩

omit [DecidableEq V] in
/-- Removing clauses keeps models. -/
theorem satF_mono {F G : Finset (Finset (V × Bool))} (hFG : F ⊆ G) {a : V → Bool}
    (h : SatF a G) : SatF a F := fun C hC => h C (hFG hC)

omit [DecidableEq V] in
/-- A superset of a satisfied clause is satisfied. -/
theorem satC_mono {C D : Finset (V × Bool)} (hCD : C ⊆ D) {a : V → Bool} (h : SatC a C) :
    SatC a D := let ⟨ℓ, hℓ, hs⟩ := h; ⟨ℓ, hCD hℓ, hs⟩

/-- **Subsumption.** A clause subsumed by another clause can be removed. -/
theorem satF_erase_subsumed {F : Finset (Finset (V × Bool))} {C D : Finset (V × Bool)}
    (hC : C ∈ F) (hCD : C ⊆ D) (hne : C ≠ D) {a : V → Bool} :
    SatF a (F.erase D) ↔ SatF a F := by
  refine ⟨fun h E hE => ?_, satF_mono (erase_subset _ _)⟩
  by_cases hED : E = D
  · subst hED
    exact satC_mono hCD (h C (mem_erase.2 ⟨hne, hC⟩))
  · exact h E (mem_erase.2 ⟨hED, hE⟩)

omit [DecidableEq V] in
/-- A tautological clause is satisfied by every assignment. -/
theorem satC_taut {C : Finset (V × Bool)} {x : V} (ht : (x, true) ∈ C) (hf : (x, false) ∈ C)
    (a : V → Bool) : SatC a C := by
  cases hx : a x
  · exact ⟨_, hf, hx⟩
  · exact ⟨_, ht, hx⟩

/-- **Tautology elimination.** -/
theorem satF_erase_taut {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)} {x : V}
    (ht : (x, true) ∈ C) (hf : (x, false) ∈ C) {a : V → Bool} :
    SatF a (F.erase C) ↔ SatF a F := by
  refine ⟨fun h E hE => ?_, satF_mono (erase_subset _ _)⟩
  by_cases hEC : E = C
  · subst hEC; exact satC_taut ht hf a
  · exact h E (mem_erase.2 ⟨hEC, hE⟩)

/-- A model of `F` with `a x = b` is a model of `F|_{x = b}`, in the form `a x = b → …`. -/
theorem satF_restrict_of_eq {F : Finset (Finset (V × Bool))} {a : V → Bool} (ha : SatF a F)
    {x : V} {b : Bool} (hx : a x = b) : SatF a (restrict F x b) :=
  hx ▸ DPLL.satF_restrict ha x

end SATPre
