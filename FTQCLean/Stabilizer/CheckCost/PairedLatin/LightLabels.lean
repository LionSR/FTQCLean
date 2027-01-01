/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.LightPieces

/-!
# A criterion for separating errors at all sparse sites

The labels of size one are the endpoints of doubles and the
centers of stars. The labels of size two are the ordinary edge
inventory and the leaf pairs. Each label of size three belongs
to a single star. This accounts for every single-site error.
-/

open Finset Function

namespace Symp.Checks.PairedLatin

/-- A check design described only by its short lists of incidences. -/
structure Light (V A T P : Type*) [DecidableEq V] where
  d : A → V × V
  t : T → Trio V
  s : P → Trio V
  single : Injective (singles d s)
  edge : Injective (ends ∘ supplied d t)
  two : ∀ i, #(ends (supplied d t i)) = 2
  leaf : Injective (fun p => leaves (s p))
  leaf_size : ∀ p, #(leaves (s p)) = 2
  leaf_ne : ∀ p i, leaves (s p) ≠ ends (supplied d t i)
  outside : ∀ p, (s p).1 ∉ leaves (s p)
  star : Injective (fun p => whole (s p))

namespace Light

open Piece

variable {V A T P : Type*} [DecidableEq V] (L : Light V A T P)

def sites : A ⊕ T ⊕ P → Piece V :=
  Sum.elim (singleEdge ∘ L.d) (Sum.elim (triangle ∘ L.t) (Piece.star ∘ L.s))

theorem valid (i : A ⊕ T ⊕ P) : (L.sites i).Valid := by
  rcases i with a | t | p
  · exact valid_edge _ (L.two (.inl a))
  · exact valid_triangle _ (fun j => L.two (.inr (t, j)))
  exact valid_star _ (L.outside p)

private abbrev Key (A T P : Type*) := (A × Bool ⊕ P) ⊕ ((A ⊕ T × Fin 3) ⊕ P) ⊕ P

private def pairs : (A ⊕ T × Fin 3) ⊕ P → Finset V :=
  Sum.elim (ends ∘ supplied L.d L.t) (fun p => leaves (L.s p))

private def key : Key A T P → Finset V :=
  Sum.elim (fun i => {singles L.d L.s i}) (Sum.elim L.pairs (fun p => whole (L.s p)))

private theorem pair_card (i : (A ⊕ T × Fin 3) ⊕ P) : #(L.pairs i) = 2 := by
  cases i with
  | inl i => exact L.two i
  | inr p => exact L.leaf_size p

private theorem whole_card (p : P) : #(whole (L.s p)) = 3 := by
  rw [whole, card_insert_of_notMem (L.outside p), L.leaf_size]

private theorem key_inj : Injective L.key := by
  have hi : Injective L.pairs := L.edge.sumElim L.leaf (fun i p => Ne.symm (L.leaf_ne p i))
  have hh : Injective (fun i => ({singles L.d L.s i} : Finset V)) := fun _ _ he =>
    L.single (singleton_inj.mp he)
  refine hh.sumElim (hi.sumElim L.star ?_) ?_
  · intro i p he
    have := L.pair_card i
    change L.pairs i = whole (L.s p) at he
    rw [he, L.whole_card] at this
    contradiction
  rintro i (j | p) he
  · have h := congrArg card (show ({_} : Finset V) = L.pairs j from he)
    rw [card_singleton, L.pair_card] at h
    contradiction
  have h := congrArg card (show ({_} : Finset V) = whole (L.s p) from he)
  rw [card_singleton, L.whole_card] at h
  contradiction

private theorem key_hits (k : Key A T P) :
    ∃ i : (A ⊕ T ⊕ P) × Fin 3, (L.sites i.1).cuts i.2 = L.key k := by
  rcases k with (⟨a, b⟩ | p) | ((a | ⟨t, j⟩) | p) | p
  · cases b
    · refine ⟨(.inl a, 0), ?_⟩
      exact congrFun (cuts_edge (L.d a)) 0
    exact ⟨(.inl a, 1), congrFun (cuts_edge (L.d a)) 1⟩
  · exact ⟨(.inr (.inr p), 0), congrFun (cuts_star (L.s p)) 0⟩
  · exact ⟨(.inl a, 2), congrFun (cuts_edge (L.d a)) 2⟩
  · exact ⟨(.inr (.inl t), j), cuts_triangle _ j⟩
  · exact ⟨(.inr (.inr p), 1), congrFun (cuts_star (L.s p)) 1⟩
  exact ⟨(.inr (.inr p), 2), congrFun (cuts_star (L.s p)) 2⟩

private theorem lookup [Finite A] [Finite T] [Finite P] :
    ∃ e : Key A T P ≃ (A ⊕ T ⊕ P) × Fin 3,
      ∀ k, (L.sites (e k).1).cuts (e k).2 = L.key k := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite P
  refine cover_equiv (s := fun i : (A ⊕ T ⊕ P) × Fin 3 => (L.sites i.1).cuts i.2)
    L.key_inj ?_ L.key_hits
  simp only [Key, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

variable [Finite A] [Finite T] [Finite P]

theorem cuts_inj : Injective (fun i : (A ⊕ T ⊕ P) × Fin 3 => (L.sites i.1).cuts i.2) := by
  obtain ⟨e, he⟩ := L.lookup
  intro i j h
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  exact congrArg e (L.key_inj ((he i).symm.trans (h.trans (he j))))

theorem cuts_size (i : (A ⊕ T ⊕ P) × Fin 3) :
    1 ≤ #((L.sites i.1).cuts i.2) ∧ #((L.sites i.1).cuts i.2) ≤ 3 := by
  obtain ⟨e, he⟩ := L.lookup
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [he]
  rcases i with i | i | p <;> simp [key, pair_card, whole_card]

end Light

end Symp.Checks.PairedLatin
