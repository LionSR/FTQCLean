/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Surface.Turns

/-!
# Counting the masks that change row

For a given set of columns, take the last *selected* column before
the change. This pivot can be any selected column except the last
one. The convention removes the multiplicity from sliding a bend
across a gap in the selected columns.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

variable {m n a b d t : ℕ}
  {e : Qubit m n ≃ Qubit a b} {X Y W : Finset (Qubit a b)}

def pivots (C : Finset (Fin (n + 1))) :=
  univ.filter fun s : Fin n => s.castSucc ∈ C ∧ ∃ j ∈ C, s.castSucc < j

theorem mem_pivots {C : Finset (Fin (n + 1))} {s : Fin n} :
    s ∈ pivots C ↔ s.castSucc ∈ C ∧ ∃ j ∈ C, s.castSucc < j := by simp [pivots]

theorem card_pivots (C : Finset (Fin (n + 1))) : (pivots C).card = C.card - 1 := by
  rcases C.eq_empty_or_nonempty with rfl | h
  · simp [pivots]
  rw [← card_erase_of_mem (C.max'_mem h)]
  apply card_bij (fun s _ => s.castSucc)
  · intro s hs
    obtain ⟨hi, j, hj, hlt⟩ := mem_pivots.mp hs
    exact mem_erase.mpr ⟨(hlt.trans_le (C.le_max' j hj)).ne, hi⟩
  · intro s _ r _ he
    exact Fin.castSucc_injective _ he
  · intro j hj
    obtain ⟨hne, hmem⟩ := mem_erase.mp hj
    have hlt := (C.le_max' j hmem).lt_of_ne hne
    refine ⟨j.castPred (hlt.trans_le (Fin.le_last _)).ne, ?_, Fin.castSucc_castPred _ _⟩
    rw [mem_pivots, Fin.castSucc_castPred]
    exact ⟨hmem, _, C.max'_mem h, hlt⟩

/-- The chosen columns, row pair, direction and pivot. -/
abbrev Pick (m n t : ℕ) :=
  Σ C : ↥((univ : Finset (Fin (n + 1))).powersetCard t), Fin m × Bool × ↥(pivots C.val)

theorem card_pick (m n t : ℕ) :
    Fintype.card (Pick m n t) = 2 * m * (t - 1) * (n + 1).choose t := by
  unfold Pick
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe, card_pivots]
  trans ∑ _ : ↥((univ : Finset (Fin (n + 1))).powersetCard t), m * (2 * (t - 1))
  · exact sum_congr rfl fun C _ => by rw [(mem_powersetCard.mp C.property).2]
  · rw [sum_const, card_univ, Fintype.card_coe, card_powersetCard, card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring

namespace Pick

def turn (P : Pick m n t) : Turn m n := ⟨P.snd.1, P.snd.2.1, P.snd.2.2.val⟩

def cols (P : Pick m n t) : Finset (Fin (n + 1)) := P.fst.val

theorem count (P : Pick m n t) : P.cols.card = t := (mem_powersetCard.mp P.fst.property).2

theorem pivot (P : Pick m n t) : P.turn.s.castSucc ∈ P.cols ∧ ∃ j ∈ P.cols, P.turn.s.castSucc < j :=
  mem_pivots.mp P.snd.2.2.property

def of (T : Turn m n) (C : Finset (Fin (n + 1))) (h : C.card = t) (hs : T.s ∈ pivots C) :
    Pick m n t :=
  ⟨⟨C, mem_powersetCard.mpr ⟨subset_univ C, h⟩⟩, T.r, T.up, ⟨T.s, hs⟩⟩

theorem ext {P Q : Pick m n t} (hc : P.cols = Q.cols) (ht : P.turn = Q.turn) : P = Q := by
  rcases P with ⟨⟨C, hc₁⟩, r, dir, ⟨s, hs⟩⟩
  rcases Q with ⟨⟨D, hc₂⟩, r', dir', ⟨s', hs'⟩⟩
  change C = D at hc
  subst D
  change (⟨r, dir, s⟩ : Turn m n) = ⟨r', dir', s'⟩ at ht
  cases ht
  rfl

end Pick

end HGP.OpenPatch
