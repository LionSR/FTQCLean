/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Indices

/-!
# Polynomially bounded recursion with a unary index
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem Fast.recurse {n : α → ℕ} {s : α → ℕ → β}
    {f : α → ℕ × β → β} {r : α → ℕ}
    (hn : Fast a unary n) (hz : Fast a b fun x => s x 0)
    (hf : Fast₂ a (both unary b) b f)
    (he : ∀ x i, i < n x → f x (i, s x i) = s x (i + 1))
    (hr : Bound (length a) r) (hl : ∀ x i, i ≤ n x → (b (s x i)).length ≤ r x) :
    Fast a b fun x => s x (n x) := by
  let T (x : α) (i : ℕ) := (i, s x i)
  let g (x : α) (p : ℕ × β) := (p.1 + 1, f x p)
  have hg : Fast₂ a (both unary b) (both unary b) g :=
    (Fast.succ.comp (Fast.fst.comp Fast.snd)).pair hf
  have hh := ((Bound.const _ 2).mul hn.unary_bound).succ.add hr
  have ht := Fast.iterate_with (s := T) hn ((Fast.const 0).pair hz) hg
    (fun x i hi => Prod.ext rfl (he x i hi)) hh
    (fun x i hi => by
      simp only [both, pair_length, unary_length, T]
      exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ hi)) (hl x i hi))
  exact Fast.snd.comp ht

theorem Fast.all {p : α → Fin n → Prop} [∀ x i, Decidable (p x i)]
    (h : ∀ i, Fast a flag fun x => decide (p x i)) :
    Fast a flag fun x => decide (∀ i, p x i) := by
  have aux (s : Finset (Fin n)) :
      Fast a flag fun x => decide (∀ i ∈ s, p x i) := by
    induction s using Finset.induction with
    | empty => simpa using (Fast.const (a := a) (b := flag) true)
    | insert i s hi ih =>
      apply ((h i).and ih).of_eq
      intro x
      apply Bool.eq_iff_iff.mpr
      simp
  simpa using aux Finset.univ

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
