/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Basic

/-!
# Resolution is sound and refutation-complete

A literal is a pair `(x, b)` (the variable `x` with polarity `b`), a clause a finite set of
literals, and a CNF formula a finite set of clauses. An assignment `a` satisfies the literal
`(x, b)` when `a x = b`, a clause when it satisfies one of its literals, and a formula when it
satisfies all of its clauses.

The **resolution rule** derives `(A ∖ {(y, true)}) ∪ (B ∖ {(y, false)})` from clauses
`A ∋ (y, true)` and `B ∋ (y, false)`.

* `Resolution.sound`: every derived clause is satisfied by every model of the formula.
* `Resolution.lift`: a derivation from the restriction `F|_{x = b}` lifts to a derivation from `F`
  of the same clause, possibly with the literal `(x, !b)` added back.
* `Resolution.complete` (Robinson 1965; Davis–Putnam 1960): an unsatisfiable formula derives the
  empty clause — by induction on the variables: refute `F|_{x = true}` and `F|_{x = false}`,
  lift, and resolve the unit clauses `{(x, false)}` and `{(x, true)}`.
* `Resolution.derives_empty_iff`: `F` derives `∅` iff `F` is unsatisfiable.
* `Resolution.card_le_two`: resolution on a 2-CNF only produces clauses of size `≤ 2`, over the
  literals of `F` (`Resolution.derives_subset_lits`) — so 2-SAT is decided in polynomial time.

## References

* J. A. Robinson, *A machine-oriented logic based on the resolution principle*, J. ACM 12 (1965).
* M. Davis, H. Putnam, *A computing procedure for quantification theory*, J. ACM 7 (1960).
-/

namespace Resolution

open Finset

variable {V : Type*} [DecidableEq V]

/-- An assignment satisfies a clause. -/
def SatC (a : V → Bool) (C : Finset (V × Bool)) : Prop := ∃ ℓ ∈ C, a ℓ.1 = ℓ.2

/-- An assignment satisfies a formula. -/
def SatF (a : V → Bool) (F : Finset (Finset (V × Bool))) : Prop := ∀ C ∈ F, SatC a C

/-- Resolution derivations from `F`. -/
inductive Derives (F : Finset (Finset (V × Bool))) : Finset (V × Bool) → Prop
  | ax {C : Finset (V × Bool)} : C ∈ F → Derives F C
  | res {A B : Finset (V × Bool)} (y : V) : Derives F A → Derives F B → (y, true) ∈ A →
      (y, false) ∈ B → Derives F (A.erase (y, true) ∪ B.erase (y, false))

/-- **Soundness of resolution.** -/
theorem sound {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)} (h : Derives F C)
    (a : V → Bool) (ha : SatF a F) : SatC a C := by
  induction h with
  | ax hC => exact ha _ hC
  | @res A B y _ _ hA hB ihA ihB =>
    obtain ⟨ℓ, hℓ, hsat⟩ := ihA
    obtain ⟨m, hm, hsat'⟩ := ihB
    by_cases hy : a y = true
    · -- `B` is satisfied by a literal other than `(y, false)`
      refine ⟨m, mem_union_right _ (mem_erase.mpr ⟨fun he => ?_, hm⟩), hsat'⟩
      rw [he] at hsat'
      simp [hy] at hsat'
    · refine ⟨ℓ, mem_union_left _ (mem_erase.mpr ⟨fun he => ?_, hℓ⟩), hsat⟩
      rw [he] at hsat
      exact hy hsat

/-- The restriction `F|_{x = b}`: drop the clauses satisfied by `x = b`, delete `(x, !b)`. -/
def restrict (F : Finset (Finset (V × Bool))) (x : V) (b : Bool) : Finset (Finset (V × Bool)) :=
  (F.filter fun D => (x, b) ∉ D).image fun D => D.erase (x, !b)

/-- **Lifting derivations** from a restriction. -/
theorem lift {F : Finset (Finset (V × Bool))} {x : V} {b : Bool} {C : Finset (V × Bool)}
    (h : Derives (restrict F x b) C) :
    ∃ C', Derives F C' ∧ C ⊆ C' ∧ C' ⊆ insert (x, !b) C := by
  induction h with
  | ax hC =>
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
    exact ⟨D, Derives.ax (mem_filter.mp hD).1, erase_subset _ _, insert_erase_subset _ _⟩
  | @res A B y _ _ hA hB ihA ihB =>
    obtain ⟨A', dA, hAA, hA'⟩ := ihA
    obtain ⟨B', dB, hBB, hB'⟩ := ihB
    refine ⟨A'.erase (y, true) ∪ B'.erase (y, false), Derives.res y dA dB (hAA hA) (hBB hB),
      union_subset_union (erase_subset_erase _ hAA) (erase_subset_erase _ hBB), ?_⟩
    intro ℓ hℓ
    rw [mem_insert, mem_union, mem_erase, mem_erase]
    rcases mem_union.mp hℓ with h | h
    · obtain ⟨hne, hm⟩ := mem_erase.mp h
      rcases mem_insert.mp (hA' hm) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl ⟨hne, h'⟩)
    · obtain ⟨hne, hm⟩ := mem_erase.mp h
      rcases mem_insert.mp (hB' hm) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr ⟨hne, h'⟩)

/-- The variables of a formula. -/
def vars (F : Finset (Finset (V × Bool))) : Finset V := F.biUnion fun C => C.image Prod.fst

lemma vars_restrict {F : Finset (Finset (V × Bool))} {x : V} {S : Finset V}
    (hF : vars F ⊆ insert x S) (b : Bool) : vars (restrict F x b) ⊆ S := by
  intro v hv
  simp only [vars, restrict, mem_biUnion, mem_image, mem_filter] at hv
  obtain ⟨_, ⟨D, ⟨hD, hxD⟩, rfl⟩, ℓ, hℓ, rfl⟩ := hv
  obtain ⟨hne, hℓD⟩ := mem_erase.mp hℓ
  have hmem : ℓ.1 ∈ insert x S :=
    hF (mem_biUnion.mpr ⟨D, hD, mem_image.mpr ⟨ℓ, hℓD, rfl⟩⟩)
  rcases mem_insert.mp hmem with h | h
  · exfalso
    obtain ⟨v, c⟩ := ℓ
    simp only at h
    subst h
    cases b <;> cases c <;> simp_all
  · exact h

lemma unsat_restrict {F : Finset (Finset (V × Bool))} (hF : ∀ a, ¬ SatF a F) (x : V) (b : Bool)
    (a : V → Bool) : ¬ SatF a (restrict F x b) := by
  intro ha
  refine hF (Function.update a x b) fun D hD => ?_
  by_cases hxD : (x, b) ∈ D
  · exact ⟨(x, b), hxD, by simp⟩
  · obtain ⟨ℓ, hℓ, hsat⟩ := ha _ (mem_image.mpr ⟨D, mem_filter.mpr ⟨hD, hxD⟩, rfl⟩)
    obtain ⟨hne, hℓD⟩ := mem_erase.mp hℓ
    refine ⟨ℓ, hℓD, ?_⟩
    have hvx : ℓ.1 ≠ x := by
      intro hv
      obtain ⟨v, c⟩ := ℓ
      simp only at hv
      subst hv
      cases b <;> cases c <;> simp_all
    rw [Function.update_of_ne hvx]
    exact hsat

/-- **Refutation completeness of resolution.** -/
theorem complete (S : Finset V) :
    ∀ F : Finset (Finset (V × Bool)), vars F ⊆ S → (∀ a, ¬ SatF a F) → Derives F ∅ := by
  induction S using Finset.induction_on with
  | empty =>
    intro F hF hunsat
    -- every clause is empty; the formula is nonempty
    have hall : ∀ C ∈ F, C = ∅ := by
      intro C hC
      by_contra hne
      obtain ⟨ℓ, hℓ⟩ := nonempty_iff_ne_empty.mpr hne
      have := hF (mem_biUnion.mpr ⟨C, hC, mem_image.mpr ⟨ℓ, hℓ, rfl⟩⟩)
      simp at this
    by_cases hFe : F = ∅
    · exact absurd (fun C hC => by simp [hFe] at hC) (hunsat fun _ => false)
    · obtain ⟨C, hC⟩ := nonempty_iff_ne_empty.mpr hFe
      rw [← hall C hC]
      exact Derives.ax hC
  | insert x S _ ih =>
    intro F hF hunsat
    obtain ⟨C₁, d₁, -, h₁⟩ := lift (ih _ (vars_restrict hF true) (unsat_restrict hunsat x true))
    obtain ⟨C₀, d₀, -, h₀⟩ := lift (ih _ (vars_restrict hF false) (unsat_restrict hunsat x false))
    simp only [insert_empty, Bool.not_true, Bool.not_false] at h₁ h₀
    rcases subset_singleton_iff.mp h₁ with rfl | rfl
    · exact d₁
    rcases subset_singleton_iff.mp h₀ with rfl | rfl
    · exact d₀
    have := Derives.res x d₀ d₁ (mem_singleton_self _) (mem_singleton_self _)
    rwa [erase_singleton, erase_singleton, empty_union] at this

/-- **Resolution decides satisfiability**: `F` derives the empty clause iff it has no model. -/
theorem derives_empty_iff (F : Finset (Finset (V × Bool))) :
    Derives F ∅ ↔ ∀ a, ¬ SatF a F := by
  refine ⟨fun h a ha => ?_, complete (vars F) F subset_rfl⟩
  obtain ⟨ℓ, hℓ, -⟩ := sound h a ha
  simp at hℓ

/-- **2-CNF is closed under resolution**: from clauses of size `≤ 2` only clauses of size `≤ 2`
are derived. Together with `derives_empty_iff`, a 2-CNF over `n` variables is decided by
saturating the polynomially many clauses of size `≤ 2` over its literals. -/
theorem card_le_two {F : Finset (Finset (V × Bool))} (hF : ∀ D ∈ F, D.card ≤ 2)
    {C : Finset (V × Bool)} (h : Derives F C) : C.card ≤ 2 := by
  induction h with
  | ax hC => exact hF _ hC
  | @res A B y _ _ hA hB ihA ihB =>
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hA, card_erase_of_mem hB]
    have := card_pos.mpr ⟨_, hA⟩
    have := card_pos.mpr ⟨_, hB⟩
    omega

/-- Derived clauses use only literals occurring in `F`, so (with `card_le_two`) resolution on a
2-CNF stays inside the finite set of clauses of size `≤ 2` over the literals of `F`. -/
theorem derives_subset_lits {F : Finset (Finset (V × Bool))} {C : Finset (V × Bool)}
    (h : Derives F C) : C ⊆ F.biUnion id := by
  induction h with
  | ax hC => exact subset_biUnion_of_mem id hC
  | res y _ _ _ _ ihA ihB =>
    exact union_subset ((erase_subset _ _).trans ihA) ((erase_subset _ _).trans ihB)

end Resolution
