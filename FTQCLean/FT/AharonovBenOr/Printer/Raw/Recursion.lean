/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Buffer

/-!
# Addressed final-layer generation through arbitrary prior protection levels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable (g : Adapter Q (words Y T)) {W : Alphabet T}
    (Z : Implementation (alphabet (g.gates G)) W n)
    (a : Adapter T (words X Q)) (L : Reader G S m)
    (P : Book G S m) (R : Reader G S m)

variable [Nonempty X] [Nonempty S] [Nonempty A] [Nonempty B]

theorem raw_recursive {u : Net G J A B} {v : Terminal G J B}
    {x : A → ℕ} {y : B → ℕ} {f : A → X} {l d' : List (Token G.Symbol)} {b k : ℕ}
    (e : A ↪ J) (ht : Z.Fits t w) (hf : Tags X x f b k)
    (hu : Spells u x y l) (hv : tailFile v y d') (r : ℕ) :
    RawRead g Z ((v.compile P R (r + 1)).finish (Entrance.compile P L (r + 1) e u))
      (copyPlan g a S (r + 1) f)
      (regionOrder S (r + 1) x) (regionOrder S (r + 1) y)
      (rawPass g a L P R b (k * Fintype.card S ^ r)
        ((pass P L R)^[r] ((Fintype.card A, Fintype.card B), l, d'))) := by
  induction r generalizing J A B k l d' with
  | zero =>
    rw [pow_zero, mul_one]
    exact raw_pass g Z a L P R e ht hf hu hv
  | succ r ih =>
    have h := (panel_file L e hu.numbered.1).seq (grow_file P hu)
    have h' := ih (L.below e) (hf.more (S := S)) h (hv.more P R hu.numbered.2)
    rw [grid_card, grid_card] at h'
    rw [pow_succ', ← Nat.mul_assoc, Function.iterate_succ_apply]
    exact h'

def rawProtected (r b d : ℕ) (l : List (Token G.Symbol)) :=
  rawPass g a L P R b (Fintype.card S ^ r)
    ((pass P L R)^[r] ((b * Fintype.card X, d * Fintype.card X), l, []))

theorem raw_protected [DecidableEq J] {u : Net G J (grid A X) (grid B X)}
    {l : List (Token G.Symbol)} (ht : Z.Fits t w)
    (hu : Spells u (blocksOf X (position A)) (blocksOf X (position B)) l) (r : ℕ) :
    RawRead g Z (physical P L R (r + 1) u) (selection S (r + 1) A a g)
      (regionOrder S (r + 1) (blocksOf X (position A)))
      (regionOrder S (r + 1) (blocksOf X (position B)))
      (rawProtected g a L P R r (Fintype.card A) (Fintype.card B) l) := by
  have hf : Tags X (blocksOf X (position A)) (fun i => i.2) (Fintype.card A) 1 := by
    refine ⟨Fintype.card_pos, Nat.one_pos, by rw [grid_card, mul_one], ?_⟩
    intro i
    rw [Nat.div_one]
    exact portAt_pos _ _
  have hx : Spells (front u) (blocksOf X (position A)) (blocksOf X (position B)) l :=
    hu.index _
  have hv : tailFile (Terminal.root G (Entrance.final J (grid A X) (grid B X)))
      (blocksOf X (position B)) [] := rfl
  have he := raw_recursive g Z a L P R (initial J (grid A X) (grid B X)) ht hf hx hv r
  rw [grid_card A X, grid_card B X, one_mul] at he
  have he' := he.index (address m (r + 1) ((J ⊕ grid A X) ⊕ grid B X))
  exact he'.index (addressed P L R (r + 1) u).enumerate

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
