/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Unary
import FTQCLean.FT.AharonovBenOr.BitMachine.FoldStep

/-!
# Comparison, halving and indexing a description list
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

theorem Fast₂.le : Fast₂ unary unary flag (fun x y => decide (x ≤ y)) := by
  apply Fast₂.mk
  apply (Fast.isZero.comp Fast₂.sub).of_eq
  intro p
  simp [Nat.sub_eq_zero_iff_le]

theorem Fast₂.lt : Fast₂ unary unary flag (fun x y => decide (x < y)) :=
  Fast₂.le.comp (Fast.succ.comp Fast.fst) Fast.snd

theorem Fast₂.eq : Fast₂ unary unary flag (fun x y => decide (x = y)) := by
  apply Fast₂.mk
  apply ((Fast₂.le.comp Fast.fst Fast.snd).and (Fast₂.le.comp Fast.snd Fast.fst)).of_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  simp [le_antisymm_iff]

theorem Fast.half : Fast unary unary fun n => n / 2 := by
  let S (_ : ℕ) (i : ℕ) := (i / 2, i % 2)
  let f (p : ℕ × ℕ) := if decide (p.2 = 0) then (p.1, 1) else (p.1 + 1, 0)
  let e := both unary unary
  have hf : Fast e e f := (Fast.isZero.comp Fast.snd).cond
    (Fast.fst.pair (Fast.const 1)) ((Fast.succ.comp Fast.fst).pair (Fast.const 0))
  have he (x i : ℕ) (_ : i < x) : f (S x i) = S x (i + 1) := by
    simp only [S, f, decide_eq_true_eq]
    split <;> apply Prod.ext <;> dsimp only <;> omega
  have hz : Fast unary e fun x => S x 0 := Fast.const (0, 0)
  have hh (x i : ℕ) (hi : i ≤ x) : (e (S x i)).length ≤ 3 * length unary x + 1 := by
    simp only [e, S, both, pair_length, unary_length, length]
    omega
  exact Fast.fst.comp (Fast.iterate (s := S) (Fast.identity unary) hz hf he
    (Bound.affine _ _ _) hh)

theorem Fast₂.drop (a : α → Bits) : Fast₂ unary (lists a) (lists a) (@List.drop α) := by
  let S (p : ℕ × List α) (i : ℕ) := p.2.drop i
  have h : Fast (both unary (lists a)) (lists a) Prod.snd := Fast.snd
  apply Fast₂.mk
  exact Fast.iterate (s := S) Fast.fst h (Fast.tail a)
    (fun x i _ => List.tail_drop) h.size (fun x i _ => drop_size _ _ _)

theorem Fast₂.get (a : α → Bits) : Fast₂ (lists a) unary (optional a) (fun t i => t[i]?) := by
  apply Fast₂.mk
  apply ((Fast.head _).comp ((Fast₂.drop a).comp Fast.snd Fast.fst)).of_eq
  intro p
  simp

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
