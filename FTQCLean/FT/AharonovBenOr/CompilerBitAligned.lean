/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitColumns

/-!
# Polynomial-time recurrence on aligned binary prefixes
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def stage (F : Pair → β) (p : Pair) (i : ℕ) :=
  (columns p - i, F (high p (columns p - i)))

theorem stage_step {F : Pair → β} {f : Bool × Bool → β → β}
    (he : ∀ p, f (low p) (F (high p 1)) = F p) (p : Pair) (i : ℕ) (hi : i < columns p) :
    colStep f p (stage F p i) = stage F p (i + 1) := by
  let j := columns p - (i + 1)
  have hj : columns p - i = j + 1 := by unfold j; omega
  simp only [colStep, stage, hj, Nat.pred_succ, high_succ p j, he]
  rfl

theorem Fast.columns_rec {F : Pair → β} {f : Bool × Bool → β → β}
    (hf : Fast₂ (both flag flag) b b f)
    (he : ∀ p, f (low p) (F (high p 1)) = F p)
    (hr : Bound (length numerals) (fun p => (b (F p)).length)) :
    Fast numerals b F := by
  obtain ⟨q, hq⟩ := hr
  have hz : Fast numerals (both unary b) (fun p => stage F p 0) := by
    apply (columns_fast.pair (Fast.const (F (0, 0)))).of_eq
    intro p
    simp [stage, high_top]
  have hq' : Bound (length numerals) (fun p => q.eval (length numerals p)) :=
    ⟨q, fun _ => le_rfl⟩
  have ht := ((Bound.const _ 2).mul columns_fast.unary_bound).succ.add hq'
  have hs (p : Pair) (i : ℕ) (_ : i ≤ columns p) :
      (both unary b (stage F p i)).length ≤
        2 * columns p + 1 + q.eval (length numerals p) := by
    simp only [both, stage, pair_length, unary_length]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      ((hq _).trans (monotone_eval q (high_size _ _)))
  have hh := Fast.iterate_with (s := stage F) columns_fast hz (colStep_fast hf)
    (stage_step he) ht hs
  apply (Fast.snd.comp hh).of_eq
  intro p
  simp [stage, high_zero]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
