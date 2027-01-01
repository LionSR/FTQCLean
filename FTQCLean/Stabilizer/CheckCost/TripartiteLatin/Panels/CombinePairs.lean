/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Extra

/-!
# Combining the edge lists of two disjoint panels

Use a disjoint union of the center sets and of the extra
endpoint sets. Side balance is inherited separately.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Combine

abbrev V (H X K Y : Type*) := Hub (H ⊕ K) (X ⊕ Y)

variable {H X K Y : Type*}

def left : Hub H X ↪ V H X K Y where
  toFun
    | .inl h => .inl (.inl h)
    | .inr (b, x) => .inr (b, .inl x)
  inj' := by rintro (h | ⟨b, x⟩) (k | ⟨c, y⟩) <;> simp

def right : Hub K Y ↪ V H X K Y where
  toFun
    | .inl k => .inl (.inr k)
    | .inr (b, y) => .inr (b, .inr y)
  inj' := by rintro (h | ⟨b, x⟩) (k | ⟨c, y⟩) <;> simp

theorem apart (x : Hub H X) (y : Hub K Y) : left x ≠ right y := by
  rcases x with h | ⟨b, x⟩ <;> rcases y with k | ⟨c, y⟩ <;> intro hh <;> cases hh

theorem separate {s : Finset (Hub H X)} {t : Finset (Hub K Y)}
    (hs : 0 < #s) : s.map left ≠ t.map right := by
  intro he
  obtain ⟨x, hx⟩ := card_pos.mp hs
  have h : left x ∈ t.map right := he ▸ mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, _, hy⟩ := mem_map.mp h
  exact apart x y hy.symm

theorem bias_left (b : Bool) (v : Hub H X) :
    bias b (left (K := K) (Y := Y) v) = bias b v := by cases v <;> rfl

theorem bias_right (b : Bool) (v : Hub K Y) :
    bias b (right (H := H) (X := X) v) = bias b v := by cases v <;> rfl

variable {W U : Type*} [DecidableEq H] [DecidableEq X] [DecidableEq K]
  [DecidableEq Y] [Fintype W] [Fintype U] (P : Pairs H X W) (Q : Pairs K Y U)

/-- Keep both edge lists, one after the other on each side. -/
def pairs : Pairs (H ⊕ K) (X ⊕ Y) (W ⊕ U) where
  x b := Sum.elim (left ∘ P.x b) (right ∘ Q.x b)
  y b := Sum.elim (left ∘ P.y b) (right ∘ Q.y b)
  apart := by
    rintro b (w | u)
    · exact fun he => P.apart b w (left.injective he)
    exact fun he => Q.apart b u (right.injective he)
  simple := by
    rintro ⟨b, w | u⟩ ⟨c, v | t⟩ he
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, ends_eq,
      Embedding.apply_eq_iff_eq] at he
    · have h : (b, w) = (c, v) := P.simple (ends_eq.mpr he)
      exact congrArg (Prod.map id Sum.inl) h
    · exact (he.elim (fun h => apart _ _ h.1) (fun h => apart _ _ h.1)).elim
    · exact (he.elim (fun h => apart _ _ h.1.symm) (fun h => apart _ _ h.1.symm)).elim
    have h : (b, u) = (c, t) := Q.simple (ends_eq.mpr he)
    exact congrArg (Prod.map id Sum.inr) h
  balance := by
    intro v
    have hv : (∃ x, v = left x) ∨ ∃ y, v = right y := by
      rcases v with (h | k) | ⟨b, x | y⟩
      · exact Or.inl ⟨.inl h, rfl⟩
      · exact Or.inr ⟨.inl k, rfl⟩
      · exact Or.inl ⟨.inr (b, x), rfl⟩
      exact Or.inr ⟨.inr (b, y), rfl⟩
    rcases hv with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simpa only [card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, comp_apply,
        ends, mem_insert, mem_singleton, Embedding.apply_eq_iff_eq, apart, false_or,
        ↓reduceIte, sum_const_zero, add_zero, bias_left] using P.balance x
    have hd (x : Hub H X) : right y ≠ left x := (apart _ _).symm
    simpa only [card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, comp_apply,
      ends, mem_insert, mem_singleton, Embedding.apply_eq_iff_eq, hd, false_or,
      ↓reduceIte, sum_const_zero, zero_add, bias_right] using Q.balance y

end Combine

end Symp.Checks.TripartiteLatin
