/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.BallIncidence

/-!
# Pauli volume lost at a single binary pivot

A fixed nonzero bit at a site leaves exactly two choices for
its label. Bounding the cost of a pivot by two copies of a
smaller ball saves a third compared with discarding the whole
site and all its nontrivial labels.
-/

open Finset QCode

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}

private theorem away_support (v : Symp ι F2) (i : ι) :
    (away {i} v).support = v.support.erase i := by
  ext j
  by_cases h : j = i
  · simp [away, h]
  simp [away, h]

omit [Fintype ι] in
private theorem recover_bit (e : ι ⊕ ι) (v w : Symp ι F2)
    (hv : v e ≠ 0) (hw : w e ≠ 0) (he : v e.swap = w e.swap)
    (ha : away {Sum.elim id id e} v = away {Sum.elim id id e} w) :
    v = w := by
  have hp := (F2.eq_one_of_ne_zero hv).trans (F2.eq_one_of_ne_zero hw).symm
  funext j
  have h := congrFun ha j
  cases e with
  | inl i =>
    rcases j with j | j <;> by_cases hj : j = i
    · subst j; exact hp
    · simpa [away, hj] using h
    · subst j; exact he
    · simpa [away, hj] using h
  | inr i =>
    rcases j with j | j <;> by_cases hj : j = i
    · subst j; exact he
    · simpa [away, hj] using h
    · subst j; exact hp
    · simpa [away, hj] using h

/-- A fixed binary bit together with an arbitrary support
restriction on the remaining sites. -/
theorem bit_volume_on (e : ι ⊕ ι) (X : Finset ι) {A : Finset (Symp ι F2)}
    (ha : ∀ v ∈ A, v e ≠ 0 ∧ v.support.erase (Sum.elim id id e) ∈ X.supportBall t) :
    #A ≤ 2 * volume t #X := by
  let i := Sum.elim id id e
  let B := univ.filter fun v : Symp ι F2 => v.support ∈ X.supportBall t
  have hb : #B = volume t #X := by unfold B; rw [← labelCount_eq, labelCount_ball]
  have hc (v : A) : away {i} v.val ∈ B := by
    rw [mem_filter, away_support]
    exact ⟨mem_univ _, (ha _ v.property).2⟩
  let f : A → F2 × B := fun v => (v.val e.swap, ⟨away {i} v.val, hc v⟩)
  have hf : Function.Injective f := by
    intro v w h
    exact Subtype.ext (recover_bit e _ _ (ha _ v.property).1
      (ha _ w.property).1 (congrArg Prod.fst h)
        (congrArg (fun z => z.2.val) h))
  have := Fintype.card_le_of_injective f hf
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hb, ZMod.card] at this

/-- Discarding just one binary pivot avoids charging all three
nonzero labels at its site. -/
theorem bit_volume (e : ι ⊕ ι) (t : ℕ) :
    #{v : Symp ι F2 | weight v ≤ t + 1 ∧ v e ≠ 0} ≤
      2 * volume t (Fintype.card ι - 1) := by
  let i := Sum.elim id id e
  let X : Finset ι := {i}ᶜ
  have hx : #X = Fintype.card ι - 1 := by unfold X; rw [card_compl, card_singleton]
  rw [← hx]
  apply bit_volume_on e X
  intro v hv
  obtain ⟨hw, he⟩ := (mem_filter.mp hv).2
  have hi : i ∈ v.support := by
    apply mem_support.mpr
    unfold i
    cases e with
    | inl j => exact .inl he
    | inr j => exact .inr he
  refine ⟨he, mem_supportBall.mpr ⟨?_, ?_⟩⟩
  · intro j hj
    exact mem_compl.mpr (fun h => (mem_erase.mp hj).1 (mem_singleton.mp h))
  rw [card_erase_of_mem hi]
  unfold weight at hw
  omega

end Symp
