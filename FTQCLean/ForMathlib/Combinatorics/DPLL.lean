/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Resolution

/-!
# The Davis–Putnam–Logemann–Loveland procedure is correct

`DPLL.dpll xs F` decides the satisfiability of a CNF formula `F` (in the clause representation
of `Resolution`) by splitting on the variables `xs` in order: it rejects as soon as the empty
clause appears, and otherwise tries both restrictions `F|_{x = true}` and `F|_{x = false}`.

* `DPLL.sat_iff_restrict` (**the splitting rule**): `F` is satisfiable iff one of its
  restrictions `F|_{x = b}` is.
* `DPLL.unsat_of_empty`: a formula containing the empty clause is unsatisfiable (the
  conflict rule).
* `DPLL.sat_of_pure` (**the pure literal rule**): if the literal `(x, !b)` occurs in no clause,
  then `F` is satisfiable iff `F|_{x = b}` is.
* `DPLL.dpll_iff` (**correctness**): if every variable of `F` is among `xs`, then
  `dpll xs F = true` iff `F` is satisfiable.

## References

* M. Davis, G. Logemann, D. Loveland, *A machine program for theorem-proving*,
  Commun. ACM 5 (1962), 394–397.
* M. Davis, H. Putnam, *A computing procedure for quantification theory*, J. ACM 7 (1960).
-/

namespace DPLL

open Finset Resolution

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- A formula containing the empty clause is unsatisfiable. -/
theorem unsat_of_empty {F : Finset (Finset (V × Bool))} (h : ∅ ∈ F) (a : V → Bool) :
    ¬ SatF a F := fun ha => by
  obtain ⟨ℓ, hℓ, -⟩ := ha ∅ h
  simp at hℓ

/-- A model of `F` with `a x = b` is a model of `F|_{x = b}`. -/
theorem satF_restrict {F : Finset (Finset (V × Bool))} {a : V → Bool} (ha : SatF a F) (x : V) :
    SatF a (restrict F x (a x)) := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := mem_image.1 hC
  obtain ⟨ℓ, hℓ, hsat⟩ := ha D (mem_filter.1 hD).1
  refine ⟨ℓ, mem_erase.2 ⟨fun h => ?_, hℓ⟩, hsat⟩
  subst h
  simp at hsat

/-- **The splitting rule.** -/
theorem sat_iff_restrict (F : Finset (Finset (V × Bool))) (x : V) :
    (∃ a, SatF a F) ↔
      (∃ a, SatF a (restrict F x true)) ∨ ∃ a, SatF a (restrict F x false) := by
  constructor
  · rintro ⟨a, ha⟩
    cases hx : a x
    · exact Or.inr ⟨a, hx ▸ satF_restrict ha x⟩
    · exact Or.inl ⟨a, hx ▸ satF_restrict ha x⟩
  · intro h
    by_contra hF
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact unsat_restrict (not_exists.1 hF) x true a ha
    · exact unsat_restrict (not_exists.1 hF) x false a ha

/-- **The pure literal rule.** -/
theorem sat_of_pure {F : Finset (Finset (V × Bool))} {x : V} {b : Bool}
    (hpure : ∀ C ∈ F, (x, !b) ∉ C) :
    (∃ a, SatF a F) ↔ ∃ a, SatF a (restrict F x b) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Function.update a x b, fun C hC => ?_⟩
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hC
    obtain ⟨hDF, hxD⟩ := mem_filter.1 hD
    obtain ⟨ℓ, hℓ, hsat⟩ := ha D hDF
    refine ⟨ℓ, mem_erase.2 ⟨fun h => hpure D hDF (h ▸ hℓ), hℓ⟩, ?_⟩
    by_cases hv : ℓ.1 = x
    · exfalso
      obtain ⟨y, c⟩ := ℓ
      simp only at hv
      subst hv
      cases b <;> cases c <;> simp_all
    · rw [Function.update_of_ne hv]; exact hsat
  · rintro ⟨a, ha⟩
    by_contra hF
    exact unsat_restrict (not_exists.1 hF) x b a ha

/-- The DPLL procedure, splitting on the variables in order. -/
def dpll : List V → Finset (Finset (V × Bool)) → Bool
  | [], F => decide (F = ∅)
  | x :: xs, F =>
      if ∅ ∈ F then false else dpll xs (restrict F x true) || dpll xs (restrict F x false)

/-- A formula without variables is satisfiable iff it has no clauses. -/
theorem sat_iff_empty {F : Finset (Finset (V × Bool))} (hF : vars F ⊆ ∅) :
    (∃ a, SatF a F) ↔ F = ∅ := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hne
    obtain ⟨C, hC⟩ := ne_empty_iff_nonempty.1 hne
    obtain ⟨ℓ, hℓ, -⟩ := ha C hC
    have : ℓ.1 ∈ vars F := mem_biUnion.2 ⟨C, hC, mem_image.2 ⟨ℓ, hℓ, rfl⟩⟩
    simpa using hF this
  · rintro rfl
    exact ⟨fun _ => false, fun C hC => by simp at hC⟩

/-- **DPLL is correct.** -/
theorem dpll_iff : ∀ (xs : List V) (F : Finset (Finset (V × Bool))),
    vars F ⊆ xs.toFinset → (dpll xs F = true ↔ ∃ a, SatF a F)
  | [], F, hF => by
    rw [dpll, decide_eq_true_iff, sat_iff_empty (by simpa using hF)]
  | x :: xs, F, hF => by
    have hF' : vars F ⊆ insert x xs.toFinset := by simpa using hF
    rw [dpll]
    split_ifs with h0
    · simp only [false_iff, not_exists]
      exact unsat_of_empty h0
    · rw [Bool.or_eq_true, dpll_iff xs _ (vars_restrict hF' true),
        dpll_iff xs _ (vars_restrict hF' false), sat_iff_restrict F x]

end DPLL
