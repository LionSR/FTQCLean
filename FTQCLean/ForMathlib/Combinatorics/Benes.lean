/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.BipartiteEdgeColoring
import Mathlib.Logic.Equiv.Prod

/-!
# Rearrangeable networks with a cost for each coordinate

A switch changes one digit of each address, keeping the addresses distinct. Any two
placements in a product of finite alphabets can be connected by using each coordinate
twice. The construction is the classical Beneš recursion, with the cost of each stage
retained so that large and small displacements can be charged differently. Unoccupied
addresses take no physical part in the switches.

Reference: V. E. Beneš, *Optimal Rearrangeable Multistage Connecting Networks*, 1964,
doi:10.1002/j.1538-7305.1964.tb04103.x. We allow the two central stages to stay separate.
-/

open Finset

namespace Benes

variable {I A X Y : Type*} {b : ℕ}

private theorem extend [Finite Y] (p q : A ↪ Y) :
    ∃ e : Equiv.Perm Y, ∀ a, e (p a) = q a := by
  classical
  let := Fintype.ofFinite Y
  let f := Function.extend p q id
  have hf (a) : f (p a) = q a := p.injective.extend_apply _ _ _
  have hinj : Set.InjOn f (Set.range p) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    rw [hf, hf] at h
    exact congrArg p (q.injective h)
  have hmap : Set.MapsTo f (Set.range p) (↑(univ : Finset Y) : Set Y) := fun _ _ ↦ mem_univ _
  obtain ⟨e, he⟩ := hmap.exists_equiv_extend_of_card_eq card_univ.symm hinj
  have hb : Function.Bijective (fun x ↦ (e x).val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Subtype.val_injective.comp e.injective, rfl⟩
  exact ⟨Equiv.ofBijective _ hb, fun a ↦ (he (p a) ⟨a, rfl⟩).trans (hf a)⟩

private theorem fiber [Fintype X] [DecidableEq Y] (e : X ≃ Fin b × Y) (y : Y) :
    (univ.filter (fun x ↦ (e x).2 = y)).card = b := by
  have hc : (univ : Finset (Fin b)).card = b := by simp
  refine Eq.trans (card_bij (fun x _ ↦ (e x).1) (fun _ _ ↦ mem_univ _) ?_ ?_) hc
  · intro a ha a' ha' h
    exact e.injective (Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm))
  · intro z _
    exact ⟨e.symm (z, y), by simp, by simp⟩

/-- A proper edge colour supplies a common first digit for the input and the output.
Deleting that digit on each side gives the two vertex sets of a regular multigraph. -/
private theorem align [Finite I] [Finite X] (i : I)
    (f g : X ≃ (I → Fin b)) :
    ∃ f' g' : X ≃ (I → Fin b), (∀ x j, j ≠ i → f' x j = f x j) ∧
      (∀ x j, j ≠ i → g' x j = g x j) ∧ ∀ x, f' x i = g' x i := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite X
  let E := Equiv.funSplitAt i (Fin b)
  let L := fun x ↦ (E (f x)).2
  let R := fun x ↦ (E (g x)).2
  obtain ⟨c, hc, hproper⟩ := BipartiteEdgeColoring.exists_proper_of_regular L R b univ
    (fiber (f.trans E)) (fiber (g.trans E))
  let col := fun x ↦ (⟨c x, hc x (mem_univ _)⟩ : Fin b)
  have switch (s : X ≃ (I → Fin b)) (hs : s = f ∨ s = g) :
      ∃ s' : X ≃ (I → Fin b), (∀ x j, j ≠ i → s' x j = s x j) ∧ ∀ x, s' x i = col x := by
    let u := fun x ↦ (col x, (E (s x)).2)
    have hu : Function.Injective u := by
      intro x y h
      by_contra hne
      have htail := (Prod.mk.inj h).2
      have hsame : L x = L y ∨ R x = R y := by
        rcases hs with rfl | rfl
        · exact Or.inl htail
        · exact Or.inr htail
      exact hproper x (mem_univ _) y (mem_univ _) hne hsame (congrArg Fin.val (Prod.mk.inj h).1)
    have hbij := (Fintype.bijective_iff_injective_and_card u).mpr
      ⟨hu, Fintype.card_congr (s.trans E)⟩
    refine ⟨(Equiv.ofBijective u hbij).trans E.symm, ?_, ?_⟩
    · intro x j hj
      simp [u, E, Equiv.funSplitAt_symm_apply, Equiv.funSplitAt_apply, hj]
    · intro x
      simp [u, E, Equiv.funSplitAt_symm_apply]
  obtain ⟨f', hf', hf⟩ := switch f (Or.inl rfl)
  obtain ⟨g', hg', hg⟩ := switch g (Or.inr rfl)
  exact ⟨f', g', hf', hg', fun x ↦ (hf x).trans (hg x).symm⟩

/-- **Two passes through the coordinates suffice.** The relation `P` may record any extra
constraints preserved by concatenation. If a switch in coordinate `i` needs `D` steps of
total cost `cost i`, two arbitrary placements are connected at the displayed cost. -/
theorem two_pass [Fintype I] (P : (A ↪ (I → Fin b)) → (A ↪ (I → Fin b)) → ℕ → ℕ → Prop)
    (h0 : ∀ p, P p p 0 0)
    (hadd : ∀ {p q r d t d' t'}, P p q d t → P q r d' t' → P p r (d + d') (t + t'))
    (D : ℕ) (cost : I → ℕ)
    (hstep : ∀ p q i, (∀ a j, j ≠ i → p a j = q a j) → P p q D (cost i))
    (p q : A ↪ (I → Fin b)) :
    P p q (2 * D * Fintype.card I) (2 * ∑ i, cost i) := by
  classical
  suffices h : ∀ S : Finset I, ∀ p q : A ↪ (I → Fin b),
      (∀ a j, j ∉ S → p a j = q a j) → P p q (2 * D * S.card) (2 * ∑ i ∈ S, cost i) by
    simpa only [card_univ] using h univ p q (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro p q he
    have hp : p = q := Function.Embedding.ext fun a ↦ funext fun j ↦ he a j (notMem_empty _)
    simpa [hp] using h0 q
  | @insert i S hi ih =>
    intro p q he
    obtain ⟨e, hq⟩ := extend p q
    obtain ⟨f', g', hf, hg, hsame⟩ := align i (Equiv.refl _) e
    let p' := p.trans f'.toEmbedding
    let q' := p.trans g'.toEmbedding
    have hl (a) (j) (hne : j ≠ i) : p a j = p' a j := (hf (p a) j hne).symm
    have hr (a) (j) (hne : j ≠ i) : q' a j = q a j :=
      (hg (p a) j hne).trans (congrFun (hq a) j)
    have hm : ∀ a j, j ∉ S → p' a j = q' a j := by
      intro a j hj
      by_cases hji : j = i
      · subst j
        exact hsame (p a)
      · rw [← hl a j hji, hr a j hji, he a j (by simp [hji, hj])]
    rw [card_insert_of_notMem hi, sum_insert hi, Nat.mul_succ,
      show 2 * D * S.card + 2 * D = D + (2 * D * S.card + D) by omega,
      show 2 * (cost i + ∑ j ∈ S, cost j) = cost i + (2 * ∑ j ∈ S, cost j + cost i) by omega]
    exact hadd (hstep p p' i hl) (hadd (ih p' q' hm) (hstep q' q i hr))

end Benes
