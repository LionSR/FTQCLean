/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DavisPutnam

/-!
# Blocked clause elimination

A clause `C ∈ F` is *blocked* on its literal `ℓ = (x, b)` if every resolvent of `C` on `ℓ`
with a clause `D ∈ F` containing `¬ℓ` is a tautology, witnessed by a literal `m ∈ C`, `m ≠ ℓ`,
whose negation lies in `D`.

* `BlockedClause.sat_of_blocked`: a model of `F ∖ {C}` either satisfies `C`, or becomes a model
  of `F` once the variable of `ℓ` is flipped.
* `BlockedClause.sat_iff_erase` (**Kullmann**): deleting a blocked clause preserves
  satisfiability.
* `BlockedClause.blocked_of_pure`: a clause containing a pure literal is blocked, so blocked
  clause elimination generalizes the pure literal rule.

## References

* O. Kullmann, *On a generalization of extended resolution*, Discrete Appl. Math. 96–97
  (1999), 149–176.
* M. Järvisalo, A. Biere, M. Heule, *Blocked clause elimination*, TACAS 2010.
-/

namespace BlockedClause

open Finset Resolution

variable {V : Type*} [DecidableEq V]

/-- `C` is blocked in `F` on its literal `(x, b)`. -/
def Blocked (F : Finset (Finset (V × Bool))) (C : Finset (V × Bool)) (x : V) (b : Bool) : Prop :=
  (x, b) ∈ C ∧ ∀ D ∈ F, (x, !b) ∈ D → ∃ m ∈ C, m ≠ (x, b) ∧ (m.1, !m.2) ∈ D

omit [DecidableEq V] in
/-- A clause containing a pure literal is blocked on it. -/
theorem blocked_of_pure {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)} {x : V}
    {b : Bool} (hC : (x, b) ∈ C) (hpure : ∀ D ∈ F, (x, !b) ∉ D) : Blocked F C x b :=
  ⟨hC, fun D hD h => absurd h (hpure D hD)⟩

/-- Repairing a model of `F ∖ {C}` that falsifies a blocked clause `C`. -/
theorem satF_update {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)} {x : V} {b : Bool}
    (hB : Blocked F C x b) {a : V → Bool} (ha : SatF a (F.erase C)) (hC : ¬ SatC a C) :
    SatF (Function.update a x b) F := by
  intro D hD
  by_cases hDC : D = C
  · subst hDC
    exact ⟨(x, b), hB.1, by simp⟩
  obtain ⟨m, hm, hs⟩ := ha D (mem_erase.2 ⟨hDC, hD⟩)
  by_cases hmx : m = (x, !b)
  · subst hmx
    obtain ⟨n, hn, hne, hnD⟩ := hB.2 D hD hm
    have hfalse : a n.1 = !n.2 := by
      have : ¬ a n.1 = n.2 := fun h => hC ⟨n, hn, h⟩
      cases h : a n.1 <;> cases h' : n.2 <;> simp_all
    refine ⟨(n.1, !n.2), hnD, DavisPutnam.upd ?_ hfalse⟩
    intro h
    obtain ⟨n1, n2⟩ := n
    simp only [Prod.mk.injEq, Bool.not_inj_iff] at h
    exact hne (by rw [h.1, h.2])
  · exact ⟨m, hm, DavisPutnam.upd hmx hs⟩

/-- Every model of `F ∖ {C}` yields a model of `F`. -/
theorem sat_of_blocked {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)} {x : V}
    {b : Bool} (hB : Blocked F C x b) {a : V → Bool} (ha : SatF a (F.erase C)) :
    ∃ a', SatF a' F := by
  by_cases hC : SatC a C
  · refine ⟨a, fun D hD => ?_⟩
    by_cases hDC : D = C
    · exact hDC ▸ hC
    · exact ha D (mem_erase.2 ⟨hDC, hD⟩)
  · exact ⟨_, satF_update hB ha hC⟩

/-- **Kullmann.** Removing a blocked clause preserves satisfiability. -/
theorem sat_iff_erase {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)} {x : V}
    {b : Bool} (hB : Blocked F C x b) : (∃ a, SatF a F) ↔ ∃ a, SatF a (F.erase C) :=
  ⟨fun ⟨a, ha⟩ => ⟨a, SATPre.satF_mono (erase_subset _ _) ha⟩,
    fun ⟨_, ha⟩ => sat_of_blocked hB ha⟩

/-- A clause is blocked in `F` iff it is blocked in `F ∖ {C}`, when `C` is not tautological
on `x`. Hence blocked clauses can be eliminated one at a time in any order in which they
remain blocked. -/
theorem blocked_erase_iff {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)} {x : V}
    {b : Bool} (hCt : (x, !b) ∉ C) : Blocked F C x b ↔ Blocked (F.erase C) C x b := by
  constructor
  · exact fun h => ⟨h.1, fun D hD => h.2 D (mem_of_mem_erase hD)⟩
  · refine fun h => ⟨h.1, fun D hD hxD => ?_⟩
    by_cases hDC : D = C
    · subst hDC; exact absurd hxD hCt
    · exact h.2 D (mem_erase.2 ⟨hDC, hD⟩) hxD

end BlockedClause
