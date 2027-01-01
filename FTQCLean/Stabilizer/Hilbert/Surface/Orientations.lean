/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Surface.MaskCover

/-!
# Comparing the two orientations

A pure mask occupies as many columns as it contains sites. A
transverse turn occupies only two columns. For a complementary mask
the shared corner fixes these two columns and the pivot convention
excludes one of them. Both tests exclude overlap for a layer of size
at least three.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

variable {m n a b d t : ℕ}
  {e : Qubit m n ≃ Qubit a b} {X Y W : Finset (Qubit a b)}

abbrev swap (m n : ℕ) : Qubit n m ≃ Qubit m n :=
  hgpSwapEquiv (Fin n) (Fin (n + 1)) (Fin m) (Fin (m + 1))

private theorem cross_sites {T : Turn m n} {U : Turn n m} {C : Finset (Fin (n + 1))}
    {D : Finset (Fin (m + 1))} (h : T.sites (Equiv.refl _) C ⊆
      insert (U.corner (swap m n)) (U.sites (swap m n) D)) : C ⊆ {U.r.castSucc, U.r.succ} := by
  intro j hj
  have hq := h (mem_image_of_mem (T.site _) hj)
  rcases mem_insert.mp hq with hh | hh
  · exact (Sum.inl_ne_inr hh).elim
  obtain ⟨k, _, he⟩ := mem_image.mp hh
  have heq : U.row k = j := congrArg Prod.snd (Sum.inl.inj he)
  rw [← heq]
  unfold Turn.row Fin.succIf
  split_ifs <;> simp

theorem Pick.plain_ne_swap (P : Pick m n t) (Q : Pick n m t) (ht : 3 ≤ t) :
    P.plain (Equiv.refl _) ≠ Q.plain (swap m n) := by
  intro h
  have hsub := cross_sites (T := P.turn) (U := Q.turn) (C := P.cols) (D := Q.cols)
    (h.le.trans (subset_insert _ _))
  have hc := card_le_card hsub
  have hne : Q.turn.r.castSucc ≠ Q.turn.r.succ := flip_ne Q.turn.r false
  rw [P.count, card_pair hne] at hc
  omega

theorem Pick.mixed_ne_swap (P : Pick m n t) (Q : Pick n m t) (ht : 3 ≤ t) (hn : n + 1 = 2 * t - 1) :
    P.mixed (Equiv.refl _) ≠ Q.mixed (swap m n) := by
  intro h
  have hcorner : P.turn.corner (Equiv.refl _) = Q.turn.corner (swap m n) := by
    have hq := h.le (mem_insert_self _ _)
    exact (mem_insert.mp hq).resolve_right (by simp [Turn.corner, Turn.sites, Turn.site,
      swap, hgpSwapEquiv])
  have hs : P.turn.s = Q.turn.r := congrArg Prod.snd (Sum.inr.inj hcorner)
  have hsub := cross_sites (T := P.turn) (U := Q.turn) (C := P.colsᶜ) (D := Q.colsᶜ)
    ((subset_insert _ _).trans h.le)
  rw [← hs] at hsub
  have hle : P.colsᶜ ⊆ {P.turn.s.succ} := by
    intro j hj
    exact (mem_insert.mp (hsub hj)).resolve_left (fun he => mem_compl.mp hj (he.symm ▸ P.pivot.1))
  have hc := card_le_card hle
  rw [count_compl, card_singleton] at hc
  omega

/-- A turn can contribute only along a chain of length exactly `2t - 1`. -/
abbrev Variant (m n t : ℕ) := { _P : Pick m n t // n + 1 = 2 * t - 1 }

abbrev Index (m n t : ℕ) := Variant m n t ⊕ Variant n m t

namespace Index

def plain : Index m n t → Finset (Qubit m n)
  | .inl P => P.val.plain (Equiv.refl _)
  | .inr P => P.val.plain (swap m n)

def mixed : Index m n t → Finset (Qubit m n)
  | .inl P => P.val.mixed (Equiv.refl _)
  | .inr P => P.val.mixed (swap m n)

theorem plain_nonsplit (P : Index m n t) : ¬ Split (plain P) := by
  cases P with
  | inl P => exact P.val.plain_nonsplit grid_refl
  | inr P => exact P.val.plain_nonsplit grid_swap

theorem mixed_split (P : Index m n t) (ht : 2 ≤ t) : Split (mixed P) := by
  rcases P with ⟨P, h⟩ | ⟨P, h⟩
  · exact P.mixed_split grid_refl (by omega)
  · exact P.mixed_split grid_swap (by omega)

theorem plain_injective (h : 3 ≤ t ∨ m ≠ n) :
    Function.Injective (plain (m := m) (n := n) (t := t)) := by
  rintro (⟨P, hp⟩ | ⟨P, hp⟩) (⟨Q, hq⟩ | ⟨Q, hq⟩) he
  · exact congrArg Sum.inl (Subtype.ext (Pick.plain_injective _ he))
  · exact (P.plain_ne_swap Q (by omega) he).elim
  · exact (Q.plain_ne_swap P (by omega) he.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (Pick.plain_injective _ he))

theorem mixed_injective (ht : 2 ≤ t) (h : 3 ≤ t ∨ m ≠ n) :
    Function.Injective (mixed (m := m) (n := n) (t := t)) := by
  rintro (⟨P, hp⟩ | ⟨P, hp⟩) (⟨Q, hq⟩ | ⟨Q, hq⟩) he
  · exact congrArg Sum.inl (Subtype.ext (Pick.mixed_injective _ (by omega) he))
  · exact (P.mixed_ne_swap Q (by omega) hp he).elim
  · exact (Q.mixed_ne_swap P (by omega) hq he.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (Pick.mixed_injective _ (by omega) he))

end Index

end HGP.OpenPatch
