/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitGrowth
import FTQCLean.FT.AharonovBenOr.CompilerBitGrids

/-!
# A whole word of variable length can be evaluated in polynomial time

The temporary products may retain redundant signed coordinates.
Their lengths are bounded before the single final division.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem Fast.product {g : α → Fin m → Grid d} {w : α → Word (Fin m)}
    (hg : Fast₂ a (index m) (grid d) g) (hw : Fast a (word m) w) :
    Fast a (grid d) fun x => FinitePrecision.product (g x) (w x) := by
  obtain ⟨r, hr, he⟩ := hg.uniform (Bound.const _ m)
  have hm (x : α) (i : Fin m) : Small (g x i) (2 ^ r x) :=
    grid_magnitude (he x i (by rw [index, unary_length]; exact i.isLt.le))
  let f (x : α) (p : Fin m × Grid d) := Grid.times (g x p.1) p.2
  have hf : Fast₂ a (both (index m) (grid d)) (grid d) f := by
    apply Fast₂.mk
    exact grid_times.comp (hg.comp Fast.fst (Fast.fst.comp Fast.snd))
      (Fast.snd.comp Fast.snd)
  have hprod (x : α) (u : Word (Fin m)) :
      reduce f x (Grid.diag d 1) u = FinitePrecision.product (g x) u := by
    induction u with
    | nil => rfl
    | cons i l ih =>
      change Grid.times (g x i) (reduce f x (Grid.diag d 1) l) = _
      rw [ih, FinitePrecision.product]
  have ht := (((Bound.const _ (d + 2)).add hr).mul hw.size).grid d
  have hs (x : α) (u : Word (Fin m)) (h : (word m u).length ≤ (word m (w x)).length) :
      (grid d (reduce f x (Grid.diag d 1) u)).length ≤
        gridBound d ((d + 2 + r x) * (word m (w x)).length) := by
    rw [hprod]
    apply grid_length
    have le := (count_le (index m) u).trans h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (d + 2 + r x) le)
    intro i j
    obtain ⟨v₁, v₂, v₃, v₄⟩ := word_small (hm x) u i j
    exact ⟨v₁.trans hp, v₂.trans hp, v₃.trans hp, v₄.trans hp⟩
  exact (hw.foldr (Fast.const (Grid.diag d 1)) hf ht hs).of_eq (fun x => hprod x _)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
