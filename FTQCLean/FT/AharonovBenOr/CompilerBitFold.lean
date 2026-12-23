/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitFoldStep
import FTQCLean.FT.AharonovBenOr.CompilerBitLength

/-!
# Folding over a list with polynomially bounded accumulators
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def accumulate (f : α → γ × β → γ) (x : α) (z : γ) (l : List β) :=
  l.foldl (fun s y => f x (s, y)) z

theorem Fast.foldl {l : α → List β} {z : α → γ} {f : α → γ × β → γ} {r : α → ℕ}
    (hl : Fast a (lists b) l) (hz : Fast a c z) (hf : Fast₂ a (both c b) c f)
    (hr : Bound (length a) r)
    (hs : ∀ x i, i ≤ (l x).length → (c (accumulate f x (z x) ((l x).take i))).length ≤ r x) :
    Fast a c fun x => accumulate f x (z x) (l x) := by
  let S (x : α) (i : ℕ) := ((l x).drop i, accumulate f x (z x) ((l x).take i))
  have h₀ : Fast a (both (lists b) c) fun x => S x 0 := hl.pair hz
  have h₁ (x : α) (i : ℕ) (hi : i < (l x).length) :
      foldStep f x (S x i) = S x (i + 1) := by
    simp only [S, List.take_succ_eq_append_getElem hi, List.drop_eq_getElem_cons hi,
      foldStep, accumulate, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h₂ := ((Bound.const _ 2).mul hl.size).succ.add hr
  have h₃ (x : α) (i : ℕ) (hi : i ≤ (l x).length) :
      (both (lists b) c (S x i)).length ≤ 2 * (lists b (l x)).length + 1 + r x := by
    rw [both, pair_length]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (drop_size _ _ _))) (hs x i hi)
  have h := Fast.iterate_with (s := S) ((Fast.list_length _).comp hl) h₀
    hf.fold_step h₁ h₂ h₃
  apply (Fast.snd.comp h).of_eq
  intro x
  simp [S]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
