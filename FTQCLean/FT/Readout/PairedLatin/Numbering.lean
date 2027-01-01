/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Blueprint
import FTQCLean.FT.Readout.PairedLatin.Slots

/-!
# The order at the common site

All rows meet the common site, once each. Visit the two axes
and then the symbols. Among symbols, all centers precede all
first leaves, which precede all last leaves. The distinguished
extra symbol goes last.
-/

open Function Symp.Checks.PairedLatin

namespace PauliReadout.PairedLatin

/-- Coordinates for the two equal axes and the three sorts
of symbols. -/
structure Numbering (H D W : Type*) (u : ℕ) where
  x : Track (H ⊕ D) W → ℕ
  x_lt : ∀ i, x i < 3 * u
  x_inj : Injective x
  y : H ⊕ D → ℕ
  y_lt : ∀ p, y p < u
  y_inj : Injective y

variable {H D W : Type*} {u : ℕ}

theorem numbering [Fintype H] [Fintype D] [Fintype W]
    (hp : Fintype.card (H ⊕ D) = u) (hw : Fintype.card W = u) :
    Nonempty (Numbering H D W u) := by
  have ht : Fintype.card (Track (H ⊕ D) W) = 3 * u := by
    rw [Fintype.card_sum, Fintype.card_sum (α := H ⊕ D) (β := W), hp, hw]
    omega
  exact ⟨⟨fun i => (Fintype.equivFinOfCardEq ht i).val, fun i => Fin.isLt _,
    Fin.val_injective.comp (Fintype.equivFinOfCardEq ht).injective,
    fun p => (Fintype.equivFinOfCardEq hp p).val, fun p => Fin.isLt _,
    Fin.val_injective.comp (Fintype.equivFinOfCardEq hp).injective⟩⟩

namespace Numbering

variable (N : Numbering H D W u)

def symbol : Symbol H D → ℕ
  | .inl none => 3 * u
  | .inl (some h) => N.y (.inl h)
  | .inr (.inl d) => N.y (.inr d)
  | .inr (.inr (.inl p)) => u + N.y p
  | .inr (.inr (.inr p)) => 2 * u + N.y p

@[simp] theorem symbol_center (p : H ⊕ D) : N.symbol (center p) = N.y p := by cases p <;> rfl

@[simp] theorem symbol_first (p : H ⊕ D) : N.symbol (firstLeaf p) = u + N.y p := rfl

@[simp] theorem symbol_last (p : H ⊕ D) : N.symbol (lastLeaf p) = 2 * u + N.y p := rfl

theorem symbol_le (z : Symbol H D) : N.symbol z ≤ 3 * u := by
  rcases z with (_ | h) | d | p | p
  · exact le_rfl
  · exact (N.y_lt (.inl h)).le.trans (by omega)
  · exact (N.y_lt (.inr d)).le.trans (by omega)
  · change u + N.y p ≤ _
    have := N.y_lt p
    omega
  change 2 * u + N.y p ≤ _
  have := N.y_lt p
  omega

theorem symbol_inj : Injective N.symbol := by
  have he (p q : H ⊕ D) : N.y p = N.y q ↔ p = q := N.y_inj.eq_iff
  rintro ((_ | h) | d | p | p) ((_ | h') | d' | p' | p') hxy <;>
    simp only [symbol, add_right_inj, he] at hxy
  all_goals first
    | contradiction
    | simp_all; done
    | (try have := N.y_lt (.inl h))
      (try have := N.y_lt (.inr d))
      (try have := N.y_lt p)
      (try have := N.y_lt (.inl h'))
      (try have := N.y_lt (.inr d'))
      (try have := N.y_lt p')
      omega

def rank : Vertex H D W → ℕ
  | .inl (false, i) => N.x i
  | .inl (true, i) => 3 * u + N.x i
  | .inr z => 6 * u + N.symbol z

theorem rank_le (j : Vertex H D W) : N.rank j ≤ 9 * u := by
  rcases j with ⟨_ | _, i⟩ | z
  · exact (N.x_lt i).le.trans (by omega)
  · change 3 * u + N.x i ≤ _
    have := N.x_lt i
    omega
  change 6 * u + N.symbol z ≤ _
  have := N.symbol_le z
  omega

theorem rank_inj : Injective N.rank := by
  rintro (⟨_ | _, i⟩ | z) (⟨_ | _, j⟩ | w) h
  all_goals simp only [rank, add_right_inj, N.x_inj.eq_iff, N.symbol_inj.eq_iff] at h
  all_goals
    try have := N.x_lt i
    try have := N.x_lt j
    first | subst_vars; rfl | omega

end Numbering

end PauliReadout.PairedLatin
