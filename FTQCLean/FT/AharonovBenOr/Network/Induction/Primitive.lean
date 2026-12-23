/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Columns

/-!
# Primitive symbols with explicit input and output names

The ideal operation is a single isometry. When marked, the slot
can be replaced by any complete channel with the very same ports.
Renaming does not add a wire or a clock tick.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {S T : Ports} {m : ℕ}

inductive Primitive (G : Alphabet Q) : {A B : Ports} → Act Q B A → Type 1 where
  | symbol (g : G.Symbol) (L : Act Q (G.output g) (G.input g))
      (he : G.gate g = KrausFamily.single L) : Primitive G L
  | ports {A B C D : Ports} {L : Act Q B A} (d : C ≃ A) (e : D ≃ B)
      (w : Primitive G L) : Primitive G (rename e d L)

namespace Primitive

variable {L : Act Q B A} {J : Type}

def place (j : J) : {A B : Ports} → {L : Act Q B A} → Primitive G L → Net G J A B
  | _, _, _, .symbol g _ _ => .gate j g
  | _, _, _, .ports d e w => .wires (place j w) d e

theorem events (w : Primitive G L) (j : J) : (w.place j).events = [j] := by
  induction w with
  | symbol => rfl
  | ports _ _ _ ih => exact ih

theorem ticks (w : Primitive G L) (j : J) : (w.place j).ticks = 1 := by
  induction w with
  | symbol => rfl
  | ports _ _ _ ih => exact ih

theorem timed (w : Primitive G L) (j : J) : (w.place j).Timed := by
  induction w with
  | symbol => trivial
  | ports _ _ _ ih => exact ih

theorem space (w : Primitive G L) (j : J) :
    (w.place j).space = max (Fintype.card A) (Fintype.card B) := by
  induction w with
  | symbol => rfl
  | ports d e _ ih =>
    rw [place, Net.space, ih, Fintype.card_congr d, Fintype.card_congr e]

theorem clean (w : Primitive G L) (j : J) (h : J → Bool) (d : Hardware G J)
    (hj : h j = false) : ∀ i, ((w.place j).run h d).op i = L := by
  induction w with
  | symbol g M he => rw [place, Net.run, he, hj]; exact fun _ => rfl
  | ports i o w ih => exact fun t => congrArg (rename o i) (ih t)

theorem gram (w : Primitive G L) : Lᴴ * L = 1 := by
  induction w with
  | symbol g M he =>
    have ht := G.complete g
    rwa [he, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at ht
  | ports d e w ih =>
    rw [rename, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ih, Matrix.submatrix_one_equiv]

end Primitive

end

end FTQCLean.AharonovBenOr.LevelReduction
