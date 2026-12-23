/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.TileLayout
import FTQCLean.FT.AharonovBenOr.Computation.Book.InstructionSet

/-!
# A scheduled substitution book on the same physical alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {c : Code Q S}

namespace Layout

variable (v : Layout G c k ρ) (h : v.count ≤ m)

def book : Book G S m := ⟨fun g => Script.place (v.script g) ((v.size g).trans h)⟩

theorem localRule : (v.book h).LocalRule (cut c ρ) k :=
  fun g a ha =>
    Protects.place (u := v.script g) (v.protects g) ((v.size g).trans h) a ha

theorem schedule (hp : ∀ g, 0 < max (Fintype.card (G.input g)) (Fintype.card (G.output g))) :
    (v.book h).Schedule v.time v.width where
  once _ := Script.place_once _ _
  timed g := (Script.place_timed _ _).mpr (v.timed g)
  ticks g := (Script.place_ticks _ _).trans (v.ticks g)
  space g := (Script.place_space _ _).le.trans
    ((v.space g).trans (Nat.le_mul_of_pos_left _ (hp g)))

end Layout

variable {W : Target.SetUp Q}

open Target

namespace Definition20

theorem ports (h : Definition20 (alphabet W) W S q ℓ) (g : (alphabet W).clocked.Symbol) :
    0 < max (Fintype.card ((alphabet W).clocked.input g))
      (Fintype.card ((alphabet W).clocked.output g)) := by
  rcases g with _ | (_ | _ | _ | _)
  · exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_left _ _)
  · let _ := h.universal.fan_in
    exact lt_of_lt_of_le (Fintype.card_pos (α := W.arity)) (le_max_left _ _)
  · exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_left _ _)
  · exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_right _ _)
  exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_left _ _)

variable (h : Definition20 (alphabet W) W S q 1)

def layout (hf : W.letters.Finite) (hq : 2 * k ≤ q) :
    Layout (alphabet W).clocked h.code k :=
  let _ := clockedFinite hf
  Recipes.layout (h.tiles hq)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
