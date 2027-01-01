/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.LightLabels

/-!
# Assembly of sparse sites and high-incidence sites

Two edge inventories determine commutation. The pair labels
supply the first, and the stars contribute an additional pair
of rays. The high-incidence sites must realize the same total
sign. A four-check lower bound on their labels suffices to
exclude collisions with every sparse site.
-/

open Finset Function

namespace Symp.Checks.PairedLatin

/-- A family of sites with large, distinct error labels. -/
structure Heavy (V J : Type*) [DecidableEq V] where
  sites : J → Piece V
  valid : ∀ i, (sites i).Valid
  large : ∀ i a, 4 ≤ #((sites i).cuts a)
  unique : Injective (fun z : J × Fin 3 => (sites z.1).cuts z.2)

namespace Light

open Piece

variable {V A T P J : Type*} [DecidableEq V] (L : Light V A T P) (H : Heavy V J)

def join : (A ⊕ T ⊕ P) ⊕ J → Piece V := Sum.elim L.sites H.sites

section

variable [Finite A] [Finite T] [Finite P]

theorem separate_join : Separate (checkRows (L.join H)) := by
  apply Piece.separate
  · rintro (i | j)
    · exact L.valid i
    exact H.valid j
  · rintro (i | j) a
    · exact card_pos.mp (L.cuts_size (i, a)).1
    exact card_pos.mp (lt_of_lt_of_le (by decide) (H.large j a))
  have hne (i : A ⊕ T ⊕ P) (j : J) (a b : Fin 3) :
      (L.sites i).cuts a ≠ (H.sites j).cuts b := by
    have h : #((L.sites i).cuts a) ≤ 3 := (L.cuts_size (i, a)).2
    intro he
    rw [he] at h
    have := H.large j b
    omega
  rintro ⟨i | j, a⟩ ⟨i' | j', b⟩ he
  · have h : (i, a) = (i', b) := L.cuts_inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · exact (hne i j' a b he).elim
  · exact (hne i' j b a he.symm).elim
  have h : (j, a) = (j', b) := H.unique he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  rfl

end

variable [Fintype A] [Fintype T] [Fintype P]

theorem price_sum : ∑ i, (L.sites i).price =
    2 * Fintype.card A + 3 * Fintype.card T + 3 * Fintype.card P := by
  simp only [sites, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, comp_apply, price_edge,
    price_triangle, price_star _ (L.leaf_size _), sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  ring

theorem sign_sum (j k : V) :
    ∑ i, (L.sites i).sign j k =
      (∑ i, edgeSign j k (supplied L.d L.t i)) +
      ∑ b, ∑ p, edgeSign j k (ray (L.s p) b) := by
  simp only [sites, supplied, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, comp_apply,
    edge_sign, triangle_sign, star_sign _ (L.leaf_size _), Fintype.sum_prod_type]
  rw [sum_comm (s := univ) (t := (univ : Finset Bool)), add_assoc]

variable [Fintype J]

/-- The two edge inventories cancel over the binary field.
The conclusion measures an actual independent basis. -/
theorem budget [Fintype V] {n k G : ℕ}
    (hn : Fintype.card A + Fintype.card T + Fintype.card P + Fintype.card J = n)
    (hk : k + Fintype.card V ≤ n)
    (hw : 2 * Fintype.card A + 3 * Fintype.card T + 3 * Fintype.card P +
      ∑ i, (H.sites i).price ≤ G)
    (hc : ∀ j l, (∑ i, edgeSign j l (supplied L.d L.t i)) =
      (∑ i, (H.sites i).sign j l) + ∑ b, ∑ p, edgeSign j l (ray (L.s p) b)) :
    StabCode.Work n k 3 G := by
  apply Piece.work _ hk (L.separate_join H)
  · intro j l
    rw [Fintype.sum_sum_type]
    change (∑ i, (L.sites i).sign j l) + ∑ i, (H.sites i).sign j l = _
    rw [L.sign_sum, hc, add_assoc (∑ i, (H.sites i).sign j l),
      F2.add_self, add_zero, F2.add_self]
  · rw [Fintype.sum_sum_type]
    change (∑ i, (L.sites i).price) + ∑ i, (H.sites i).price ≤ _
    rwa [L.price_sum]
  rwa [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, ← add_assoc]

end Light

end Symp.Checks.PairedLatin
